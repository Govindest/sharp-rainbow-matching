"""Exact replay of the finite comparisons in REPORT.md.
Run from this directory: python verify_progression.py
"""
from itertools import permutations
from math import comb
from fractions import Fraction
from explore import D, P, triples, val

T = list(triples())
print('ideals, retained pairs:', len(D), len(T))
assert (len(D), len(T)) == (980,176443)
for n, expected in [(3,6),(4,8),(5,12)]:
    N = n*n
    W = [val(p,n) for p in P]
    best = -N*2
    for t in T:
        a,b,c = sorted(W[i] for i in t)
        best = max(best,min(a,b-N,c-2*N))
    assert best == expected
    print('small n, maximum obstructed offset:', n,best)

# Coefficients of p_i(n)-(3n-2+r*n*n), using t=n-5.
Q = [[tuple(sum(p[k]*comb(k,j)*3**(k-j) for k in range(j,4))-q
            for j,q in enumerate((13+25*r,3+10*r,r,0))) for p in P]
     for r in range(3)]
G = [{i for i,q in enumerate(rows) if all(x<=0 for x in q)} for rows in Q]
misses = sum(all(i not in G[r] for r,i in enumerate(u))
             for t in T for u in permutations(t))
assert misses == 0
print('ordered comparisons, uncovered:', 6*len(T),misses)

# The large-n witness has a surplus n^2-6n+3 in the third family.
# Exact rational isolators for its two real roots.
f = lambda x: x*x-6*x+3
for a,b in [(Fraction(1,2),Fraction(1)), (Fraction(5),Fraction(11,2))]:
    assert f(a)*f(b)<0
    print('root bracket:',a,b,'endpoint values:',f(a),f(b))
