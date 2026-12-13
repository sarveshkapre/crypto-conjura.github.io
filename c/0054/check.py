"""Exact, finite checks of the case distinctions in proof.tex.

The examples test correctness and the probability calculation. These toy
tables make no computational security claim. Run with python3 check.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

counts = Counter()
seeds = range(4)
keys = range(2)

# Each decoder mask gives the subset of encodings it correctly inverts.
# The other strings deliberately decode incorrectly.
def first(x):
    return (x+1) % 4

def second(t):
    return 1-t

def u(mask, y):
    x = (y-1) % 4
    return x if mask >> x & 1 else (x+1) % 4

def v(mask, z):
    t = 1-z
    return t if mask >> t & 1 else 1-t

# Correctness for all 16 maps, including constant and colliding maps.
# A ciphertext includes a random tape. Opening checks for the correct key.
def send(key, msg, tape):
    return (key, msg, tape)

def read(key, ciphertext):
    assert key == ciphertext[0]
    return ciphertext[1]

for pk in product(keys, repeat=len(seeds)):
    for r,t,i,j in product(seeds, keys, range(16), range(4)):
        p = pk[r]
        q = t
        if u(i, first(r)) != r or v(j, second(t)) != t:
            continue
        for a,b,x in product(keys, keys, seeds):
            C = send(p,second(t),a)
            D = send(q,first(r),b)
            match = pk[x] == p
            if match and u(i,first(x)) == x:
                special = (1,p,q,i,j,C,send(q,first(x),b))
                _,p0,q0,i0,j0,C0,D0 = special
                recovered = v(j0,read(pk[r],C0))
                out = u(i0,read(recovered,D0))
                assert p0 == pk[r] and q0 == recovered
                if x == r:
                    assert special == (1,p,q,i,j,C,D)
                    counts["actual key"] += 1
                elif match:
                    counts["different matching seed"] += 1
                    assert out != r  # returning the actual seed would fail
            else:
                assert x != r
                out = read(pk[r],send(p,x,b))
                if match:
                    counts["candidate check necessary"] += 1
                    assert u(i,read(t,send(q,first(x),b))) != x
            assert out == x
            counts["correct decryptions"] += 1

    # The sorted-rank label gives a unique accepting message within each fiber.
    def label(x):
        return sum(pk[y] == pk[x] for y in range(x))

    for x,r in product(seeds,repeat=2):
        assert ((pk[x],label(x)) == (pk[r],label(r))) == (x==r)
        counts["label"] += 1

# Four equally likely hidden states, three public views. An arbitrary event
# can split two hidden states with exactly the same view.
views = (0,0,1,2)
for table in product(range(-2,3),repeat=3):
    g = [Fraction(table[w],2) for w in views]
    second_moment = sum(x*x for x in g)/len(g)
    for x in set(g):
        # Independent local and challenge scores taking values +/- 1.
        score = sum(a*b*(1+a*x)*(1+b*x)/4 for a,b in product((-1,1),repeat=2))
        assert score == x*x
    for event in range(1,1<<len(g)):
        selected = [x for h,x in enumerate(g) if event >> h & 1]
        lhs = Fraction(len(selected),len(g))*(sum(selected)/len(selected))**2
        assert lhs <= second_moment
        counts["conditioning"] += 1
        if not sum(g) and lhs:
            counts["cancellation"] += 1

assert all(counts[k] for k in ("candidate check necessary","cancellation",
                               "different matching seed","actual key"))
print(dict(counts))
