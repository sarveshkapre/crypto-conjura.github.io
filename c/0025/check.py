"""Small exact tests for the translated-encoding argument, Python 3."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def shift(t, a):
    a %= len(t)
    return t[a:] + t[:a]


def interfaces():
    cases = invalid = controls = 0
    for p in [2, 3, 5]:
        labels = range(p+1)
        for table in permutations(labels, p):
            index = {z: i for i, z in enumerate(table)}
            def add(a, b, x, y):
                if x not in index or y not in index:
                    return None
                return table[(a*index[x]+b*index[y]) % p]
            for s in range(p):
                moved = shift(table, s)
                inv = {z: i for i, z in enumerate(moved)}
                for d in range(p):
                    assert add(1, 1, table[s], table[d]) == moved[d]
                for a, b, x, y in product(range(p), range(p), labels, labels):
                    raw = add(a, b, x, y)
                    cases += 1
                    if x not in inv or y not in inv:
                        invalid += 1
                        assert raw is None
                        continue
                    want = moved[(a*inv[x]+b*inv[y]) % p]
                    assert add(1, 1-a-b, raw, table[s]) == want
                    controls += raw != want
    assert invalid and controls
    print("relative additions", cases, "invalid", invalid, "correction needed", controls)


def chain():
    p = 3
    tables = list(permutations(range(p+1), p))
    # Output bits depend on another address selected using the first label.
    def bit(t):
        return (t[0] + t[t[0] % p]) % 2
    def distance(i, j):
        return sum(bit(shift(t, i)) != bit(shift(t, j)) for t in tables)
    d = {(i, j): distance(i, j) for i, j in product(range(p), repeat=2)}
    def D(i, j):
        return d[i % p, j % p]
    tests = controls = 0
    for a, b, c, e, x, y, z in product(range(p), repeat=7):
        r = (c+e-b) % p  # B11
        u, v = b-c, x+b-c-y
        w = r+v-e
        assert (z+w-x-z+y) % p == 0
        for i, j, k, l in product(range(p), repeat=4):
            rhs = D(a+i, b+j)+D(c+j, x+k)+D(y+k, r+j)+D(e+j, z+l)
            assert D(a+i, x+z-y+l) <= rhs
            controls += D(a+i, x+z-y+1+l) > rhs
            tests += 1
    assert controls
    print("four-edge checks", tests, "wrong endpoint controls", controls)


def learner():
    # Pure constraints on a two-coordinate broadcast. Keep multiplicities.
    p = 3
    vectors = list(product(range(p), repeat=2))
    forms = vectors[1:]
    def cost(f):
        return 2+sum(x != 0 for x in f)
    def val(f, x):
        return (f[0]*x[0]+f[1]*x[1]) % p
    stats = Counter()

    def visit(U, tau, spent, yes, leaves):
        assert yes <= 2
        for f in forms:
            vals = Counter(val(f, x) for x in U)
            if len(vals) < 2:
                continue
            for v, n in sorted(vals.items()):
                if n >= len(U)*tau*cost(f):
                    for answer in [False, True]:
                        part = [x for x in U if (val(f, x) == v) == answer]
                        visit(part, tau, spent+cost(f), yes+answer, leaves)
                    return
        leaves.append((U, spent))
        stats['leaves'] += 1

    for denom in range(4, 13):
        tau = Fraction(1, denom)
        pools = []
        for t in range(3):
            U = [x for i, x in enumerate(vectors) for _ in range(1+(i+2*t)**2 % 5)]
            leaves = []
            visit(U, tau, 0, 0, leaves)
            assert sum(len(s) for s, w in leaves) == len(U)
            assert sum(len(s)*w for s, w in leaves)*tau <= 2*len(U)
            stats['cost bounds'] += 1
            for s, _ in leaves:
                for f in forms:
                    vals = tuple(sorted(Counter(val(f, x) for x in s).items()))
                    pools.append((vals, cost(f)))
        for (P, u), (Q, v) in product(set(pools), repeat=2):
            if len(P) == len(Q) == 1:
                continue
            hist = Counter()
            for (x, i), (y, j) in product(P, Q):
                hist[(x+y) % p] += i*j
            assert max(hist.values()) <= tau*max(u, v)*sum(hist.values())
            stats['mixed tests'] += 1
    assert stats['mixed tests']
    print(dict(stats))


if __name__ == "__main__":
    interfaces()
    chain()
    learner()
