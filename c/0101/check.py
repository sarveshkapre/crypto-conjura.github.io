"""Cover extraction for the graph reduction, with finite regression checks.

Wires 0..n-1 are inputs. Gates are in topological order, each a tuple
(op, operand, ...) with op in {'&', '|', '~'}. Constants use wires -1, -2.
Circuit arguments are pairs (list of gates, output wire). The algorithm
assumes the graph and functional promises in the note. It does not test
circuit equivalence or call a minimum-cover algorithm.
"""
from itertools import combinations
from collections import Counter

ZERO, ONE = -1, -2


def clean(n, circuit, fixes=None):
    gates, out = circuit
    wire = {k: k for k in range(-2, n)}
    wire.update(fixes or {})
    kept = []
    for i, (op, *args) in enumerate(gates, n):
        a = wire[args[0]]
        if op == '~':
            if a in (ZERO, ONE):
                wire[i] = ONE if a == ZERO else ZERO
                continue
            if a >= n and kept[a-n][0] == '~':
                wire[i] = kept[a-n][1]
                continue
            gate = (op, a)
        else:
            b = wire[args[1]]
            stop = ZERO if op == '&' else ONE
            if a == b or stop in (a, b) or min(a, b) < 0:
                wire[i] = stop if stop in (a, b) else max(a, b)
                continue
            # Absorption and complementary inputs remove every triangle.
            for x, y in ((a, b), (b, a)):
                if y < n:
                    continue
                child, *xs = kept[y-n]
                if x in xs:
                    wire[i] = stop if child == '~' else y if child == op else x
                    break
            if i in wire:
                continue
            gate = (op, a, b)
        wire[i] = n + len(kept)
        kept.append(gate)
    out = wire[out]
    live = {out}
    for i in reversed(range(n, n + len(kept))):
        if i in live:
            live.update(kept[i-n][1:])
    idx = {x: x for x in range(-2, n)}
    result = []
    for i, (op, *args) in enumerate(kept, n):
        if i in live:
            idx[i] = n + len(result)
            result.append((op, *(idx[j] for j in args)))
    return result, idx[out]


def advance(n, circuit, D):
    """If no restriction saved enough gates, carry out the frontier move of OpenGoat §5.7."""
    gates, out = circuit
    dep = set(D)
    for j, (op, *args) in enumerate(gates, n):
        if not dep.intersection(args):
            continue
        if op == '~':
            dep.add(j)
            continue
        x, y = args
        if y in dep:
            x, y = y, x
        assert x in dep and y not in dep
        g = list(gates)
        if op == '|':
            # Redirect the frontier OR to its literal, keep the old y.
            g[j-n] = ('|', x, ZERO)
            g.append(('|', out, y))
            return clean(n, (g, n + len(g) - 1)), 'lift'
        # Set y to one in all of its original readers. Keep y for the guard.
        assert op == '&' and y >= n
        for t, gate in enumerate(gates):
            g[t] = (gate[0], *(ONE if a == y else a for a in gate[1:]))
        g.extend([('~', y), ('|', out, n + len(g))])
        return clean(n, (g, n + len(g) - 1)), 'exchange'
    raise ValueError("no frontier")


def run_vertices(adj):
    """Follow a degree-two path until it contains six distinct vertices."""
    for start in sorted(adj):
        if len(adj[start]) != 2:
            continue
        for second in sorted(adj[start]):
            path = [start, second]
            while len(adj[path[-1]]) == 2:
                if len(path) == 6:
                    return path[1:-1]
                z, = adj[path[-1]] - {path[-2]}
                if z in path:
                    break
                path.append(z)
    raise ValueError("no run")


def extract(n, edges, circuit, stats=None):
    """Use sorted pairs of integer vertex labels between 0 and n-1."""
    stats = Counter() if stats is None else stats
    original = set(edges)
    edges = set(edges)
    C = clean(n, circuit)
    free, stack = set(), []
    while edges:
        adj = {}
        for a, b in sorted(edges):
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
        leaf = None
        for x in adj:
            if len(adj[x]) != 1:
                continue
            p, = adj[x]
            other = [v for v in adj[p] - {x} if len(adj[v]) == 1]
            if other or len(adj[p]) <= 2:
                leaf = (x, p, other)
                break
        if leaf:
            x, p, other = leaf
            if other:
                C = clean(n, C, {x: ZERO})
                edges.remove(tuple(sorted((x, p))))
                stack.append(('swap', p, other[0]))
                stats['swap'] += 1
                continue
            if len(edges) == 1 and not free:
                stack.append(('add', p))
                stats['last'] += 1
                break
            for val in (ZERO, ONE):
                child = clean(n, C, {x: val})
                if len(child[0]) + 2 <= len(C[0]):
                    break
            else:
                raise ValueError("no leaf restriction")
            C = child
            deleted = {x}
            if val == ONE:
                free.add(p)
                deleted.add(p)
            stack.append(('add', p))
            stats['leaf'] += 1
        else:
            D = run_vertices(adj)
            bound = (1 + len(C[0])) ** 2
            for step in range(bound):
                chosen = None
                for x in D:
                    for val, drop in ((ZERO, 3), (ONE, 4)):
                        child = clean(n, C, {x: val})
                        if len(child[0]) + drop <= len(C[0]):
                            chosen = (x, val, child)
                            break
                    if chosen:
                        break
                if chosen:
                    break
                size = len(C[0])
                C, move = advance(n, C, D)
                assert len(C[0]) <= size
                stats[move] += 1
            if not chosen:
                raise ValueError("insufficient gate savings")
            x, val, C = chosen
            deleted = {x}
            if val == ZERO:
                stack.append(('add', x))
                stats['zero'] += 1
            else:
                deleted.update(adj[x])
                free.update(adj[x])
                stack.append(('add', *sorted(adj[x])))
                stats['one'] += 1
        edges = {(a, b) for a, b in edges if a not in deleted and b not in deleted}
    cover = set()
    for op, x, *rest in reversed(stack):
        if op == 'swap' and x not in cover:
            cover.remove(rest[0])
        cover.update([x, *rest] if op == 'add' else [x])
    assert all(x in cover or y in cover for x, y in original)
    assert len(original) + len(cover) <= len(circuit[0]) + 1
    return cover


def subdivision(n, edges):
    # Internal vertices come in sixes. Keep each path oriented for decoding.
    paths, graph = {}, set()
    for j, (u, v) in enumerate(sorted(edges)):
        first = n + 6*j
        p = [u, *range(first, first + 6), v]
        paths[u, v] = p
        graph.update(tuple(sorted(e)) for e in zip(p, p[1:]))
    return n + 6*len(edges), graph, paths


def lift_cover(paths, cover):
    result = set(cover)
    for (x, y), p in paths.items():
        assert x in cover or y in cover
        result.update(p[2:7:2] if x in cover else p[1:7:2])
    return result


def decode(n, paths, large):
    cover = {v for v in large if v < n}
    for x, y in paths:
        if x not in cover and y not in cover:
            cover.add(x)
    assert len(cover) + 3*len(paths) <= len(large)
    return cover


def encode(n, edges, cover):
    gates, terms = [], []

    def emit(*gate):
        gates.append(gate)
        return n + len(gates) - 1

    groups = {}
    for a, b in sorted(edges):
        if a not in cover:
            a, b = b, a
        assert a in cover
        groups.setdefault(a, []).append(b)
    for a, others in groups.items():
        value = others[0]
        for b in others[1:]:
            value = emit('|', value, b)
        terms.append(emit('&', a, value))
    out = terms[0]
    for value in terms[1:]:
        out = emit('|', out, value)
    assert len(gates) <= len(edges) + len(cover) - 1
    return gates, out


def table(n, circuit):
    # One bit per assignment, used only for small regression cases.
    mask = (1 << (1 << n)) - 1
    w = {ZERO: 0, ONE: mask}
    for i in range(n):
        w[i] = sum(1 << x for x in range(1 << n) if (x >> i) & 1)
    for j, (op, a, *rest) in enumerate(circuit[0], n):
        if op == '~':
            w[j] = mask ^ w[a]
        elif op == '&':
            w[j] = w[a] & w[rest[0]]
        else:
            w[j] = w[a] | w[rest[0]]
    return w[circuit[1]]


def check():
    count, stats = 0, Counter()
    n = 4
    pairs = list(combinations(range(n), 2))
    for bits in range(1, 1 << len(pairs)):
        E = {e for j, e in enumerate(pairs) if bits >> j & 1}
        m, H, paths = subdivision(n, E)
        for z in range(1 << n):
            cover = {i for i in range(n) if z >> i & 1}
            if not all(x in cover or y in cover for x, y in E):
                continue
            C = encode(m, H, lift_cover(paths, cover))
            small = decode(n, paths, extract(m, H, C, stats))
            assert len(small) <= len(cover)
            assert all(x in small or y in small for x, y in E)
            count += 1

    # Two guard edges stay outside the four middle vertices. The
    # extractor must do the frontier moves before a restriction saves enough gates.
    n = 9
    E = {(i, i+1) for i in range(8)} | {(0, 8)}
    D = [1, 2, 3, 4]
    target = table(n, encode(n, E, set(range(n))))
    for op in ('|', '&'):
        for shared in (2, 4):
            gates = [('&', 6, 7), ('&', 7, 8)]
            def emit(*g):
                gates.append(g)
                return n + len(gates) - 1
            wire = list(range(n))
            for k in range(0, 4, shared):
                h = n if op == '|' else emit('|', emit('~', 6), emit('~', 7))
                for i in D[k:k+shared]:
                    wire[i] = emit(op, i, h + i%2 if op == '|' else h)
                    if op == '&':
                        wire[i] = emit('|', wire[i], n + i%2)
            terms = [emit('&', wire[i], wire[i+1]) for i in range(6)]
            terms.append(emit('&', 0, 8))
            y = emit('|', n, n+1)
            for term in terms:
                y = emit('|', term, y)
            C = clean(n, (gates, y))
            assert table(n, C) == target
            nxt, move = advance(n, C, D)
            assert table(n, nxt) == target and len(nxt[0]) <= len(C[0])
            assert move == ('lift' if op == '|' else 'exchange')
            if shared == 2:
                assert len(nxt[0]) == len(C[0])
            elif op == '&':
                assert len(nxt[0]) < len(C[0])
            extract(n, E, C, stats)
    assert stats['lift'] and stats['exchange']
    # Exercise non-monotone rewrites of every seven-cycle cover circuit.
    n = 7
    cycle = {(i, i+1) for i in range(6)} | {(0, 6)}
    target = table(n, encode(n, cycle, set(range(n))))
    rewrites = 0
    for z in range(1 << n):
        cover = {i for i in range(n) if z >> i & 1}
        if not all(x in cover or y in cover for x, y in cycle):
            continue
        base, out = encode(n, cycle, cover)
        for j, (op, a, b) in enumerate(base):
            # Express one gate by De Morgan and conserve later references.
            new = base[:j] + [('~', a), ('~', b),
                              ('|' if op == '&' else '&', n+j, n+j+1),
                              ('~', n+j+2)]
            for gate in base[j+1:]:
                new.append((gate[0], *(v+3 if v >= n+j else v for v in gate[1:])))
            C = (new, out+3)
            assert table(n, C) == target
            extract(n, cycle, C, stats)
            rewrites += 1
    print(count, "subdivision cases,", rewrites, "De Morgan cases")
    print("Extractor steps", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check()
