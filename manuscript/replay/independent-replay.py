#!/usr/bin/env python3
"""Independent exact replay for context/REPORT.md. Run with python3 review_exact.py."""
from fractions import Fraction
from itertools import permutations, product
from math import comb


def witness(n, kind):
    U = list(product(range(1, n + 1), repeat=3))
    if kind == 1:
        tests = (lambda x,y,z:x==1 and y<=2,
                 lambda x,y,z:x==1 or (x==2 and y<=2),
                 lambda x,y,z:x<=2 or y<=2)
        expected = (2*n, n*n+2*n, 4*n*n-4*n)
        e = 2*n
    elif kind == 2:
        tests = (lambda x,y,z:(x==1 and z==1) or (x<=2 and y==1),
                 lambda x,y,z:x==1 or (x==2 and 1 in (y,z)) or (x>=3 and y==z==1),
                 lambda x,y,z:x<=2 or y==1)
        expected = (14, 37, 65)
        e = 12
    else:
        tests = (lambda *u:u.count(1)>=2, lambda *u:1 in u, lambda *u:1 in u)
        expected = (3*n-2,)+(n**3-(n-1)**3,)*2
        e = 3*n-2
    A,B,C = [[x for x in U if test(*x)] for test in tests]
    sizes = tuple(map(len, (A,B,C)))
    offsets = tuple(s-r*n*n for r,s in enumerate(sizes))
    assert sizes == expected and min(offsets) == e
    # Brute force on actual ambient tuples, without compression or traces.
    count = 0
    for a in A:
        for b in B:
            if all(i != j for i,j in zip(a,b)):
                for c in C:
                    if all(k != i and k != j for i,j,k in zip(a,b,c)):
                        count += 1
    assert count == 0
    print(f'witness n={n}: {sizes}, offsets={offsets}, rainbows={count}')


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def run():
    for n, kind in [(3,1), (4,1), (5,2), (6,3), (7,3), (8,3)]:
        witness(n, kind)
    q = lambda x:x*x-6*x+3
    signs = tuple(q(x) for x in (Fraction(1,2), 1, 5, Fraction(11,2)))
    assert signs == (Fraction(1,4), -2, -2, Fraction(1,4))
    print('q checks:', signs)

    # Zero-based trace coordinates; build ideals by making include/exclude
    # decisions in a linear extension and checking the immediate predecessors.
    T = list(product(range(3), repeat=3))
    I = {x:i for i,x in enumerate(T)}
    req = []
    for x in T:
        req.append(sum(1<<I[x[:k]+(x[k]-1,)+x[k+1:]] for k in range(3) if x[k]))
    def ideals(i, sofar):
        if i == len(T):
            yield sofar
        else:
            yield from ideals(i+1, sofar)
            if sofar & req[i] == req[i]:
                yield from ideals(i+1, sofar | (1<<i))
    D = sorted(ideals(0, 0))
    idx = {m:i for i,m in enumerate(D)}
    assert len(D) == len(idx) == 980
    full = (1<<len(T))-1

    # Each trace perfect matching uses every level of each coordinate once.
    # Label it using two permutations of the second/third coordinates in
    # first-coordinate order; then assign its points to the three colours.
    P = list(permutations(range(3)))
    colored = [abc for p in P for q in P
               for abc in permutations(tuple(I[(i,p[i],q[i])] for i in range(3)))]
    assert len(colored) == len(set(colored)) == 216
    rows = []
    for A in D:
        compatible = [0]*len(T)
        for a,b,c in colored:
            if A & (1<<a):
                compatible[c] |= (1<<b)
        rows.append(tuple((1<<i,m) for i,m in enumerate(compatible) if m))

    # Shifted extension coefficients in t=n-5. Generate the cutoff
    # coefficients by multiplying (t+5)^2, rather than copying constants.
    ext, val, tests = [], [], []
    for mask in D:
        z = [T[i].count(2) for i in bits(mask)]
        cs = tuple(sum(comb(j,k)*3**(j-k) for j in z if j>=k) for k in range(4))
        ext.append(cs)
        val.append(tuple(sum((n-2)**j for j in z) for n in (3,4,5)))
        sq = tuple(sum(a*b for i,a in enumerate((5,1)) for j,b in enumerate((5,1)) if i+j==k) for k in range(4))
        base = (3*5-2,3,0,0)
        tests.append(tuple(all(x<=b+r*s for x,b,s in zip(cs,base,sq)) for r in range(3)))

    # Scan every unordered pair, even when its completion mask is smaller
    # than the second mask. This by itself suffices for the independent check:
    # the pair can be put into either order, and its maximal completion can
    # play the third role. The author's filter is also audited separately.
    allmax = [-100]*3
    keptmax = [-100]*3
    n2 = (9,16,25)
    pairs = kept = orders = bad = 0
    direct_bad = 0
    for i, row in enumerate(rows):
        for j in range(i,len(D)):
            B = D[j]
            forb = sum(bit for bit, partners in row if partners & B)
            # This lookup is also a numerical check of the upset lemma.
            k = idx[full ^ forb]
            pairs += 1
            triple = (i,j,k)
            if not tests[k][2]:
                direct_bad += int(not(tests[i][0] or tests[j][1]))
                direct_bad += int(not(tests[j][0] or tests[i][1]))
            scores = []
            for ni, ss in enumerate(n2):
                u,v,w = sorted(val[a][ni] for a in triple)
                score = min(u,v-ss,w-2*ss)
                scores.append(score)
                allmax[ni] = max(allmax[ni],score)
            if j<=k:
                kept += 1
                for ni,score in enumerate(scores):
                    keptmax[ni] = max(keptmax[ni],score)
                for a,b,c in permutations(triple):
                    orders += 1
                    bad += int(not(tests[a][0] or tests[b][1] or tests[c][2]))
    assert (pairs, direct_bad) == (480690, 0)
    assert allmax == keptmax == [6,8,12]
    assert (kept, orders, bad) == (176443, 1058658, 0)
    # Literal-exhaustiveness caveat in the wording of the filter.
    A = 1 << I[0,0,0]
    B = sum(1<<i for i,(x,y,z) in enumerate(T) if z<2 or (x<2 and y<2))
    def complete(A, B):
        return full ^ sum(bit for bit, partners in rows[idx[A]] if partners & B)
    C = complete(A,B)
    assert A<C<B<complete(A,C)
    assert (B | (1<<I[0,2,2])) in idx
    assert (B | (1<<I[0,2,2])) & ~complete(A,C) == 0
    print('literal mask-filter caveat (A, C, B, max third of (A,C)):',
          (A,C,B,complete(A,C)))
    print(f'ideals={len(D)}, trace labelled perfect matchings={len(colored)}')
    print(f'all unordered pairs={pairs}, both pair orders with maximal last role, failures={direct_bad}, maxima={allmax}')
    print(f'retained={kept}, all orders (with multiplicity)={orders}, failures={bad}, maxima={keptmax}')


if __name__ == '__main__':
    run()
