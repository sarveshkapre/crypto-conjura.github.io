"""Finite checks for the note on auxiliary breaking relations.

Each cell is a synthetic table entry. No external files or data.
Run with python3 -IB check.py.
"""
from itertools import product
from random import Random


def stage(n, q, trial):
    rng = Random(19301 + n * 23 + trial * 151 + q * 31)
    cap, seeds = 1 << n, 1 << (n*n)
    assert cap * cap * q * 2 < seeds
    # A set of short values, including repeated and empty ones, and
    # lengths straddling the enumeration threshold. One adversary table.
    choices = [0, 1, cap-1, cap, cap+1, cap*2]
    lengths = [choices[(x+trial) % len(choices)] for x in range(cap)]
    pool = 1 + trial % 5

    def run(x, i, read):
        # Later queries depend on previous replies. Symbols 1 through
        # cap can be frozen without fixing the suffix of a long answer.
        v = (x % pool + i + trial) % cap
        for j in range(q):
            r = (i * cap**2 + x*cap + v + j*17) % seeds
            v = read(str(v), r)
        return str(v % 2) if i <= lengths[x] else '#'

    frozen = {}
    def record(y, r):
        return frozen.setdefault((y, r), rng.randrange(cap))

    prefix = [''.join(run(x, i, record) for i in range(1, cap+1))
              for x in range(cap)]
    touched = {r for _, r in frozen}
    assert 2*len(touched) < seeds
    reps = {w.split('#')[0]: x for x, w in enumerate(prefix) if '#' in w}

    def final(y, r):
        if (y, r) in frozen:
            return frozen[y, r]
        if r not in touched and y in reps:
            return reps[y]
        return (r + len(y)) % cap

    g = [''.join(run(x, i, final) for i in range(1, lengths[x]+1))
         for x in range(cap)]
    assert all((y+'#'*cap)[:cap] == prefix[x] for x, y in enumerate(g))
    # Seeds outside touched have identical planted entries on every
    # represented value. Check one such seed and all touched seeds.
    free = next(r for r in range(len(touched)+1) if r not in touched)
    for y in set(g):
        if len(y) >= cap:
            assert g[next(x for x in range(cap) if g[x] == y)] == y
        else:
            assert g[final(y, free)] == y
            wins = seeds - len(touched) + sum(g[final(y, r)] == y for r in touched)
            assert 2*wins > seeds
    return len(reps) < sum(l < cap for l in lengths)


def check():
    trials = [stage(n, q, i) for n in range(3, 7)
              for q in range(1, 9) if (2 << (2*n))*q < 1 << (n*n)
              for i in range(12)]
    repeats = sum(trials)
    assert repeats > 0
    print(len(trials), "stages,", repeats, "with repeated short values")
    rows = [r for r in product(range(5), repeat=3) if sum(r)]
    for a, b in product(rows, repeat=2):
        agree = sum(u*v for u, v in zip(a, b))
        assert 0 < sum(a)*max(b) >= agree
    print(len(rows)**2, "nonempty rectangles")
    for n in range(1, 257):
        for j in range(n+1):
            assert 2*(j*j+(n-j)**2) == n*n+(2*j-n)**2
    print("bit-guessing identity for denominators 1 through 256")


if __name__ == "__main__":
    check()
