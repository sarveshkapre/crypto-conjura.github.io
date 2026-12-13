"""Exact finite checks for the terminal transcript note. No dependencies."""
from fractions import Fraction as F
from itertools import product
from random import Random


def route(g, trial):
    # First visits only. Early stopping and later choices depend on answers.
    n = len(g)
    free = list(range(n))
    j = trial
    while free:
        x = free.pop(j % len(free))
        yield x
        j = (j*5 + 3*g[x] + 1) % 23
        if j % 5 == 0:
            break


def swap(h, g, path):
    a, b = list(h), list(g)
    for x in path:
        a[x], b[x] = b[x], a[x]
    return tuple(a), tuple(b)


def reverse(h, g, trial, backwards=True):
    order = list(range(len(h)))
    if backwards:
        order.reverse()
    for i in order:
        p = list(route(g, trial))
        h, g = swap(h, g, p[i:i+1])
    return h, g


def sq(v, w):
    return sum((a-b)**2 for a, b in zip(v, w))


def variance(tables, value, x, m):
    # E ||v - E_x v||^2 by resampling coordinate x independently.
    return F(sum(sq(value[h], value[h[:x]+(i,)+h[x+1:]])
                 for h in tables for i in range(m)), 2*m*len(tables))


def adaptive(n, m, trial):
    tables = list(product(range(m), repeat=n))
    rng = Random(8053*n + 33*m + trial)
    value = {h: tuple(rng.randrange(-5, 6) for _ in range(4)) for h in tables}
    w = [variance(tables, value, x, m) for x in range(n)]
    delta = wrong = 0
    seen = set()
    for h, g in product(tables, repeat=2):
        p = list(route(g, trial))
        u, v = swap(h, g, p)
        assert list(route(u, trial)) == p
        assert swap(u, v, list(route(u, trial))) == (h, g)
        assert reverse(h, g, trial) == (u, v)
        wrong += reverse(h, g, trial, False) != (u, v)
        seen.add((u, v))
        delta += sq(value[u], value[h])
    assert len(seen) == len(tables)**2
    assert F(delta, len(seen)) <= 2*n*n*max(w)
    return len(seen), wrong


def learner(seed):
    # A transcript selected with an oracle-dependent weight. This tests
    # the local inequalities, without assuming quantum realizability.
    n, m, d = 4, 2, 4
    rng = Random(seed)
    tables = list(product(range(m), repeat=n))
    vec = {h: (rng.randrange(-4, 5), rng.randrange(-4, 5)) for h in tables}
    coins = range(7)

    def response(h, r):
        path = list(route(h, r+seed))
        z = sum(h[i] for i in path) + r
        return None if z % 3 else z % 2

    # Use unnormalized amplitudes with a large constant component in
    # some trials, forcing the learner to stop at intermediate nodes.
    offset = (0, 50, 200, 2000, 66, 80)[seed % 6]
    vec = {h: (a+offset, b-offset) for h, (a, b) in vec.items()}
    eps = F(1, 2)
    scale = F(7, 5)
    counts = {h: [sum(response(h, r) == k for r in coins) for k in range(2)]
              for h in tables}
    cost = F()
    leaves = []

    def walk(domain, free):
        nonlocal cost
        w = {x: variance(domain, vec, x, m) for x in free}
        mass = sum(sum(counts[h])*sum(b*b for b in vec[h]) for h in domain)
        p = scale * F(mass, len(domain)*len(coins))
        threshold = eps**2 * p / (8*d*d*scale)
        if p and max(w.values(), default=0) > threshold:
            x = max(w, key=w.get)
            cost += p * F(len(domain), len(tables))
            kids = [[h for h in domain if h[x] == j] for j in range(m)]
            child_weight = sum(variance(k, vec, z, m)
                               for k in kids for z in free if z != x)/m
            assert child_weight == sum(w.values())-w[x]
            for kid in kids:
                walk(kid, free-{x})
            return
        # Check sqrt(F) <= sqrt(D)+eps*sqrt(P) in integer count units.
        modal = max(range(2), key=lambda k: sum(counts[h][k] for h in domain))
        err = sum(counts[h][1-modal]*sum(b*b for b in vec[h]) for h in domain)
        dis = sum(counts[h][k]*vec[h][1-k]**2 for h in domain for k in range(2))
        assert max(0, err-dis-eps**2*mass)**2 <= 4*eps**2*dis*mass
        leaves.append(n-len(free))

    walk(tables, set(range(n)))
    initial = sum(variance(tables, vec, i, m) for i in range(n))
    assert cost*eps**2 <= 8*scale*d*d*initial
    return set(leaves)


def check_scale():
    # A variable number of distinct queries. Sample a matching path by
    # drawing the tape and dummy function conditioned on the message.
    tables = list(product(range(2), repeat=4))
    runs = []
    for g, r in product(tables, range(7)):
        p = list(route(g, r))
        runs.append((g, r, p, (sum(g[x] for x in p)+r) % 3, g[p[-1]]))
    tested = 0
    for message in range(3):
        paths = [row for row in runs if row[3] == message]
        scale = F(len(paths), len(runs)) * 16
        for h, key in product(tables, range(2)):
            expected = F(sum(g == h and k == key for g, _, _, _, k in paths), 7)
            prob = sum(F(2**len(p), 16*len(paths)) for g, _, p, _, k in paths
                       if k == key and all(h[i] == g[i] for i in p))
            assert prob*scale == expected
            tested += 1
    print(tested, "exact sampler identities")


if __name__ == "__main__":
    check_scale()
    cases = [adaptive(n, m, i) for n, m in [(4, 2), (5, 2), (3, 4)]
             for i in range(8)]
    control = sum(x[1] for x in cases)
    assert control > 0
    print(sum(x[0] for x in cases), "pairs,", control, "wrong-order disagreements")
    depths = set().union(*(learner(i) for i in range(144)))
    assert depths == set(range(5))
    print("144 learner instances, terminal depths", sorted(depths))
