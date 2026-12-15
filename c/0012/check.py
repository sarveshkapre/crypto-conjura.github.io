"""Exact arithmetic for the pairwise trace argument, Python 3.10+.

No packages or input. Supports are labelled, including the empty support.
The checks verify finite inequalities only. See the note for the proof
and for the hypotheses of the cited upper bounds.
"""

from fractions import Fraction as F
from math import comb, prod


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def count(n, w):
    """Number with a given support of size w in a length 2n MDS graph."""
    if not w:
        return 1
    return sum((-1)**i * comb(w, i) * (256**(w-n-i) - 1)
               for i in range(w-n))


D = 255**16
sigma = F(9, 128)
e = 255 * sigma**8
K = 1 + 255 * F(126 + 4, 128**2)
require(K == F(24767, 8192))


def columns():
    counts = [count(4, w) for w in range(9)]
    require(counts == [1, 0, 0, 0, 0, 255, 64005, 16323825, 4162570275])
    z = b = 0
    for mask in range(2**16):
        rows = [(mask >> (4*j)) & 15 for j in range(4)]
        w = [rows[j].bit_count() + sum((row >> j) & 1 for row in rows)
             for j in range(4)]
        h = mask.bit_count()
        require(sum(w) == 2*h)
        a = 255**(16-h) * prod(counts[t] for t in w)
        if not a:
            continue
        z += a
        for j in range(4):
            if rows[j] & (1 << j):
                b += a // counts[w[j]] * 255 * comb(w[j]-2, w[j]-5)
    gap = 2*D - z
    require(gap == 439568859252703002358675781250)
    require(b == 12192758257583688165328807800000000)
    return F(gap, D) - e * F(b, D) - ((1+e)**16 - 1 - 16*e)


def full():
    z = D
    error = F(0)
    for h in range(9, 17):
        w = 2*h
        a = count(16, w)
        z += comb(16, h) * a * 255**(16-h)
        for k in range(1, h+1):
            cost = sum(comb(w-2*k, i) * 256**(w-16-i)
                       for i in range(w-2*k+1) if 0 < w-16-i < 2*k)
            error += (F(comb(16, h) * comb(h, k) * min(a, cost), 255**h)
                      * e**k)
    require(2*D - z == 332098493527949575118850)
    return F(2*D - z, D) - error


def bls(n, x, ell, s):
    """Beyne, Leander and Schuett, corrected Theorem 3, x = sqrt(q)-1."""
    out = F(2, x)**(2*n) + (ell+2)*s**(2*ell+2)
    for k in range(2, ell+1):
        c = (1+F(1, x))**k * comb(2*n, k) * sum(
            comb(2*n-k, n-i) * 2**i for i in range(1, k))
        out += c * s**(2*k) / x**(2*n-2*k)
    return out


def upper():
    # Squared Frobenius norm on the nonempty support subspace.
    frob = sum(F(comb(4, i)*comb(4, j), 255**(i+j))
               * (count(4, i+j) - F(255**(i+j), 256**4-1))**2
               for i in range(1, 5) for j in range(1, 5))
    a = F(13, 100000)
    require(frob < a*a)
    # Corrected BLS p. 26. Bound the top eigenvalue of the 2 by 2
    # symmetric matrix by testing the shifted principal minors.
    t = 254*sigma**4 * 20 / 15**6
    b2 = sigma**6 + 6*t
    c = F(646, 10**6)
    s = F(9, 10000)
    require(2*sigma**6 + 16*t < c*c)
    require(s > c > a and (s-a)*(s-c) > b2)
    require(bls(4, 65535, 3, s) < F(1, 2**78))
    require(bls(16, 15, 12, sigma) < F(1, 2**64))
    print("Squared norm bounds checked for four and two layers.")


if __name__ == "__main__":
    for name, lower, delta, exponent in [
            ("columns", columns(), F(5, 2**32), 74), ("full", full(), F(1, 2**50), 102)]:
        require(lower > delta)
        require(delta**4 * 2**(3*exponent) > K**64)
        print(f"{name} trace gap > {delta} and radius > 2^-{exponent}")
    upper()
