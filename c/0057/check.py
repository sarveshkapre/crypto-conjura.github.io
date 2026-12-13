"""Exact finite checks for the shared-scalar note. Run with Python 3."""
from collections import Counter
from itertools import product
from functools import reduce
from operator import xor


def four_roots():
    # F4 uses the binary basis 1, omega. Only binary scalings are needed.
    for delta in range(4):
        pairs = Counter()
        views = Counter()
        for roots in product(range(2), repeat=4):
            u = sum(roots) % 2
            v = reduce(xor, (a * bit for a, bit in enumerate(roots)))
            w = reduce(xor, ((a ^ delta) * bit for a, bit in enumerate(roots)
                             if a != delta))
            assert w == v ^ (delta * u)
            pairs[u, v] += 1
            views[roots[:delta] + roots[delta+1:], u] += 1
        assert len(pairs) == 8 and set(pairs.values()) == {2}
        assert len(views) == 16 and set(views.values()) == {1}


def small_projection(r):
    # One binary u, r-bit masks, and 2r source blocks.
    q = 1 << r
    masks = list(product(range(q), repeat=r))
    samples = [(u, z, tuple((a, a ^ (u << i)) for i, a in enumerate(z)))
               for u in range(2) for z in masks]
    projections = []
    for delta in range(q):
        choice = frozenset(2*i + ((delta >> i) & 1) for i in range(r))
        assert all(not (choice <= t or t <= choice) for t in projections)
        projections.append(choice)
        views = Counter()
        for u, z, pairs in samples:
            y = tuple(pair[(delta >> i) & 1] for i, pair in enumerate(pairs))
            assert reduce(xor, y) == reduce(xor, z) ^ (delta * u)
            views[y, u] += 1
        assert len(views) == 2 * q**r and set(views.values()) == {1}
    # Nonzero directions with changed u must vanish on at most one choice.
    hits = Counter()
    for u, z, pairs in samples:
        if not u:
            continue
        invisible = [i for i, t in enumerate(projections)
                     if all(pairs[j//2][j % 2] == 0 for j in t)]
        assert len(invisible) <= 1
        hits.update(invisible)
    assert hits == Counter(range(q))


def redraw_counts(h):
    # Every Boolean function of h independent bits, every hidden subset.
    # Compare the independent completion with the sum of one-root changes.
    n = 1 << h
    for f in product(range(2), repeat=n):
        flip = [sum(f[x] != f[x ^ (1 << i)] for x in range(n))
                for i in range(h)]
        for mask in range(n):
            shifts = [a for a in range(n) if a & mask == a]
            changed = sum(f[x] != f[x ^ a] for x in range(n) for a in shifts)
            single = sum(flip[i] for i in range(h) if mask & (1 << i))
            # A fresh bit flips with probability 1/2.
            assert 2 * changed <= len(shifts) * single
            assert 2 * changed <= len(shifts) * n


def conditional_agreement():
    # Two equiprobable output values per receiver view, sender choice random.
    # Rows are sender choices, columns are u. Use exact integer comparisons.
    for cells in product(range(4), repeat=6):
        rows = [cells[i:i+2] for i in range(0, 6, 2)]
        mass = sum(cells[::2])
        if not mass or mass != sum(cells[1::2]):
            continue
        for a, b in rows:
            assert a*a + b*b <= mass * (a + b)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    four_roots()
    for size in (1, 2, 3):
        small_projection(size)
        redraw_counts(size)
    conditional_agreement()
    print("Passed: four roots, projections, redraw counts, conditional agreement.")
