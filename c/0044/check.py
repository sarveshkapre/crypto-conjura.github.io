"""Finite tests of the weighted rank bound in the note on c/0044."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def compress(points, m):
    if not m:
        return {0} if points else set()
    counts = Counter(p[:-1] for p in points)
    left = compress(set(counts), m-1)
    right = compress({a for a, n in counts.items() if n >= 2}, m-1)
    assert right <= left
    return left | {a | (1 << (m-1)) for a in right}


def ranks(points, m, prime):
    # Exact row reduction over F_2 and F_3, one monomial at a time.
    basis = {}
    for d in range(m+1):
        for A in combinations(range(m), d):
            row = [prod(p[i] for i in A) % prime for p in points]
            for j, r in basis.items():
                if row[j]:
                    row = [(x-row[j]*y) % prime for x, y in zip(row, r)]
            if any(row):
                j = next(j for j, x in enumerate(row) if x)
                basis[j] = [x*pow(row[j], -1, prime) % prime for x in row]
        yield len(basis)


def check(prime, m):
    grid = list(product(range(prime), repeat=m))
    # A prefix-dependent process with atom cap 9/10, with positive
    # probability on every symbol. Denominators are scale**m.
    scale = 10*(prime-1)
    weights = [prod(9*(prime-1) if x == sum(p[:j]) % prime else 1
                    for j, x in enumerate(p)) for p in grid]
    assert sum(weights) == scale**m
    for mask in range(1 << len(grid)):
        points = [p for j, p in enumerate(grid) if mask >> j & 1]
        mass = sum(x for j, x in enumerate(weights) if mask >> j & 1)
        family = compress(points, m)
        assert mass*10**m <= scale**m*sum(9**(m-a.bit_count()) for a in family)
        for d, rank in enumerate(ranks(points, m, prime)):
            assert rank >= sum(a.bit_count() <= d for a in family)
            for r in range(max(1, d), m+1):
                if rank < comb(r, d):
                    assert mass*10**m <= scale**m*sum(
                        comb(m, i)*9**(m-i) for i in range(r))
    return 1 << len(grid)


if __name__ == "__main__":
    count = check(2, 4) + check(3, 2)
    print("Verified the rank and probability bounds on", count, "subsets.")
