"""Exact finite checks for the helper sampling note. Standard library only."""
from fractions import Fraction as F
from itertools import product


def enumerated(weights, trials):
    # The only valid evaluation tuple for index i must appear in the hints.
    # Enumerate joint choices of the live Bob and the simulated Bobs.
    denom = sum(weights)
    miss = 0
    for word in product(range(len(weights)), repeat=trials+1):
        i, *samples = word
        hints = {(j, 0): 1 for j in samples}
        if hints.get((i, 0)) != 1:
            count = 1
            for j in word:
                count *= weights[j]
            miss += count
    return F(miss, denom**(trials+1))


def check():
    ncases = 0
    for k in range(2, 5):
        for w in product(range(3), repeat=k):
            if not sum(w):
                continue
            law = [F(a, sum(w)) for a in w]
            acc = 0
            for t in range(1, 6):
                miss = enumerated(w, t)
                assert miss == sum(p*(1-p)**t for p in law)
                acc += miss
                area = sum(1-p-(1-p)**(t+1) for p in law)
                assert acc == area
                bound = (k-1)*(1-F(k-1, k)**t)
                assert acc <= bound
                assert (acc == bound) == (len(set(w)) == 1)
                if k == 2 and w[0] == w[1]:
                    assert acc / t == F(2**t-1, t*2**t)
                ncases += 1
    print(ncases, "finite distributions and budgets checked")

    # A single rare index suffices. Work with integer event counts.
    for t in range(1, 2049):
        d = 1 << (2*t-1).bit_length()
        assert 2*t <= d < 4*t
        assert 8*t*(d-1)**t > d**(t+1)
    print("rare-index bound checked for 2048 budgets")


if __name__ == "__main__":
    check()
