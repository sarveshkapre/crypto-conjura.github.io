"""Exact checks for c/0024. Python 3, standard library. No asymptotic claims."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def lists():
    """Full formal path and merge calculation, including affine constants."""
    p, support = 7, range(1, 7)
    s = len(support)
    cases = list(product(support, repeat=4))
    match = [set(t[:2]) & set(t[2:]) for t in cases]
    # Any nonzero y can be absorbed by scaling the output form.
    forms = controls = tight = 0
    for a, b, c, d, e in product(range(p), repeat=5):
        values = [(a*i+b*j+c*k+d*l+e) % p for i, j, k, l in cases]
        if any((a, b, c, d, e)):
            assert values.count(0) <= s**3
        ids = 0
        for i, j in product(range(2), repeat=2):
            f, g = (a, b), (c, d)
            if not (e or f[1-i] or g[1-j]) and (f[i]+g[j]) % p == 1:
                ids += 1
        assert ids <= 2
        ok = sum(v in w for v, w in zip(values, match))
        assert ok <= ids*s**3 + (4-ids)*s**2
        controls += ok > 4*s**2  # omitting identity pairs would fail
        tight += ids == 2
        forms += 1
    assert controls and tight == 4
    # General rescaling and first match cost for small alphabets.
    checked = 0
    for size, length in product(range(1, 7), range(1, 6)):
        rows = Counter(len(set(t)) for t in product(range(size), repeat=length))
        cost = sum(Q(count*size*length, d) for d, count in rows.items())
        assert cost <= (size+length)*size**length
        checked += 1
    print("affine forms", forms, "negative controls", controls, "scan costs", checked)


def paths():
    """Exhaust a family of adaptive trees on weighted marginals.

    Values repeat across coin indices. A leaf retains the unary constraints
    and a log of the missed mixed tests. Test the proof under overlap by
    taking every singleton as the hypothetical error set, at every corner.
    """
    xs, ys = [0, 0, 1, 2, 3, 5, 6], [0, 1, 1, 2, 4, 5, 5, 6]
    X, Y = tuple(range(len(xs))), tuple(range(len(ys)))
    space = set(product(X, Y))
    totals = Counter()
    for start, denom in product(range(13), [2, 3, 4, 5, 7, 9]):
        tau, depth = Q(1, denom), 4
        layers = Counter()
        actual = Counter()
        hits = Counter()
        error = Counter()
        raw = Counter()
        root = len(space)

        def visit(U, V, log, j, seed):
            if not U or not V:
                return
            rect = set(product(U, V))
            cell = {(a, b) for a, b in rect if all(f[a] != g[b] for f, g in log)}
            layers[j] += len(rect)
            actual[j] += len(cell)
            if j == depth:
                totals['leaves'] += 1
                hits.update(cell)
                raw.update(rect)
                # h counts completions inside the true cell, including repeats.
                h = {}
                for a, b in cell:
                    count = 0
                    for x, y in rect:
                        other = ((x, b), (a, y), (x, y))
                        if all(z in cell for z in other):
                            count += 1
                            for i, z in enumerate(other):
                                error[i, z] += Q(1, len(rect))
                    h[a, b] = count
                for q in set(h.values()):
                    bad = sum(v <= q for v in h.values())
                    assert bad**3 <= q * len(rect)**2
                    totals['densities'] += 1
                return
            f = [(a*a + (seed+1)*a + j) % 7 for a in xs]
            g = [((seed*2+3)*b + seed + 1) % 7 for b in ys]
            P, Qv = Counter(f[a] for a in U), Counter(g[b] for b in V)
            heavy = {v for v, n in P.items() if n*denom > len(U)}
            assert len(heavy) <= denom
            ranks = {v: i+1 for i, v in enumerate(sorted(Qv, key=lambda v: -Qv[v]))}
            light_guesses = sum(ranks[f[a]] for a, b in cell
                                if f[a] == g[b] and f[a] not in heavy)
            assert light_guesses <= len(rect)
            totals['guesses'] += light_guesses
            for v in heavy:
                rows = [a for a in U if f[a] == v]
                for bit in [0, 1]:
                    cols = [b for b in V if (g[b] == v) == bit]
                    visit(rows, cols, log, j+1, 2*seed+bit)
            light = [a for a in U if f[a] not in heavy]
            visit(light, V, log+[(f, g)], j+1, 2*seed)
            for v in (P.keys() & Qv.keys()) - heavy:
                visit([a for a in light if f[a] == v], [b for b in V if g[b] == v],
                      log, j+1, 2*seed+1)

        visit(X, Y, [], 0, start)
        assert hits == Counter(space)
        for j in range(depth+1):
            assert actual[j] == root and layers[j] <= root*(1+tau)**j
        for i, z in product(range(3), space):
            assert error[i, z] <= 1
            totals['pointwise errors'] += 1
        totals['overlap controls'] += sum(v > 1 for v in raw.values())
        totals['trees'] += 1
    assert totals['guesses'] and totals['overlap controls']
    print(dict(totals))


def spans():
    """All ordered samples of four vectors in F_3^2, including zero."""
    vectors = list(product(range(3), repeat=2))
    def dot(a, b):
        return (a[0]*b[0]+a[1]*b[1]) % 3
    # Test span via every separating functional. A functional can be
    # the mixed difference selected after seeing the other samples.
    counts = Counter()
    for v in product(vectors, repeat=4):
        essential = set()
        for g in vectors:
            nonzero = [j for j in range(4) if dot(v[j], g)]
            if len(nonzero) == 1:
                essential.add(nonzero[0])
        assert len(essential) <= 2
        counts[len(essential)] += 1
    assert counts[2]
    print("span profiles", dict(counts))


if __name__ == "__main__":
    lists()
    paths()
    spans()
