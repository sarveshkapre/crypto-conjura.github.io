"""Exact finite checks for c/0042. No asymptotic or security claim."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb


def solve(rows, n, signs):
    reserve = {}
    for j in range(n):
        positions = [i for i, row in enumerate(rows) if row >> j & 1]
        if len(positions) == 1:
            reserve[positions[0]] = j
    pending = {i for i in range(len(rows)) if i not in reserve}
    x = 0
    # Set variables from low to high, maximizing equations settled now.
    def error(i):
        return ((x & rows[i]).bit_count() ^ (signs >> i)) & 1
    for j in range(n):
        fixed = [i for i in pending if rows[i].bit_length() == j+1]
        if 2*sum(error(i) for i in fixed) > len(fixed):
            x |= 1 << j
        pending.difference_update(fixed)
    assert not pending
    for i, j in reserve.items():
        x ^= error(i) << j
    assert not any(error(i) for i in reserve)
    return sum(1-error(i) for i in range(len(rows))), len(reserve)


def private_rows():
    n, k, m = 5, 3, 4
    supports = [sum(1 << i for i in t) for t in combinations(range(n), k)]
    checked = 0
    for rows in combinations_with_replacement(supports, m):
        for signs in range(1 << m):
            solved, own = solve(rows, n, signs)
            assert 2*solved >= m+own
            checked += 1
    total = sum(sum(sum(row >> j & 1 for row in rows) == 1 for j in range(n))
                for rows in product(supports, repeat=m))
    assert total*n**(m-1) == len(supports)**m*m*k*(n-k)**(m-1)
    print("private-row instances", checked, "mean over ordered supports", len(supports)**m)


def masking():
    # Arbitrary overlapping additional codewords, plus disjoint odd blocks.
    tests = strata = 0
    for sizes in [(1, 1, 1), (3, 3), (1, 3, 3), (5, 3), (3, 3, 3)]:
        m = sum(sizes)
        blocks = [((1 << s)-1) << sum(sizes[:i]) for i, s in enumerate(sizes)]
        for extra in [0, 3, 45 % (1 << m)]:
            C = {0}
            for v in blocks + [extra]:
                C |= {x ^ v for x in C}
            for num, den in [(1, 4), (2, 5)]:
                bins = defaultdict(Counter)
                for z in range(1 << m):
                    rep, j = z, 0
                    for B in blocks:
                        diff = 2*(z & B).bit_count() - B.bit_count()
                        if abs(diff) == 1:
                            j += 1
                            if diff == 1:
                                rep ^= B
                    assert z ^ rep in C
                    r = z.bit_count()
                    mass = num**r * (den-num)**(m-r)
                    for u in C:
                        bins[rep, j, u ^ z][r-rep.bit_count()] += mass
                        tests += 1
                for (rep, j, y), counts in bins.items():
                    assert y ^ rep in C
                    b = rep.bit_count()
                    constant = num**b * (den-num)**(m-b-j)
                    assert counts == Counter({i: constant*comb(j, i)*num**i*(den-num)**(j-i)
                                              for i in range(j+1)})
                    strata += 1
    print("weighted assignments", tests, "conditional distributions", strata)


def parity():
    m = 8
    code = {sum(3 << j for j in range(0, m, 2) if mask >> (j//2) & 1)
            for mask in range(1 << (m//2))}
    w = m//4
    wrong = fixed_wrong = 0
    for z, u in product(range(1 << m), code):
        if (z ^ u).bit_count() % 2 != w % 2:
            wrong += 3**(m-z.bit_count())
            fixed_wrong += z.bit_count() == w
    assert fixed_wrong == 0 and 2*wrong == len(code)*(4**m-2**m)
    print("even code control", wrong, "of", len(code)*4**m, "versus zero")


if __name__ == "__main__":
    private_rows()
    masking()
    parity()
