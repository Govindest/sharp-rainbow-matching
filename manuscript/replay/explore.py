from itertools import product
from collections import Counter
U=list(product(range(1,4),repeat=3))
I={u:i for i,u in enumerate(U)}
ALL=(1<<27)-1

def ideals():
    def gen(h):
        t=len(h)
        if t==9:
            yield sum(1<<I[a,b,c] for a,b,c in U if c<=h[(a-1)*3+b-1]);return
        cap=min(h[t-1] if t%3 else 3,h[t-3] if t>=3 else 3)
        for x in range(cap+1): yield from gen(h+[x])
    return sorted(gen([]))

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b

def coef(d):
    p=[0]*4
    for i in bits(d): p[U[i].count(3)]+=1
    return tuple(p)

D=ideals()
assert len(set(D))==980
P=[coef(x) for x in D]
R={x:i for i,x in enumerate(D)}

def triples():
    # images[i][j] = forbidden third mask for one tuple i and ideal j
    rest=[[1<<I[tuple(6-a[k]-b[k] for k in range(3))] if all(x!=y for x,y in zip(a,b)) else 0 for b in U] for a in U]
    bd=[list(bits(x)) for x in D]
    from functools import reduce
    from operator import or_
    images=[[reduce(or_,(row[b] for b in J),0) for J in bd] for row in rest]
    for i,J in enumerate(bd):
        for j in range(i,len(D)):
            z=ALL^reduce(or_,(images[a][j] for a in J),0)
            k=R[z]
            if j<=k:
                yield i,j,k

def val(p,n):
    m=n-2
    return sum(x*m**i for i,x in enumerate(p))

def main():
    T=list(triples());print('triples',len(T))
    for n in [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,40,60,100,1000,10000]:
        V=[val(p,n) for p in P]; N=n*n
        # mask order is not size order, so sort the last-mentioned triple by size
        def score(t):
            a,b,c=sorted(V[i] for i in t)
            return min(a,b-N,c-2*N)
        e=max(map(score,T));W=[tuple(sorted(t,key=lambda i:V[i])) for t in T if score(t)==e]
        w=W[0]
        print(n,e,len(W),tuple(D[i] for i in w),tuple(P[i] for i in w),tuple(V[i] for i in w), tuple(V[i]-t*N for t,i in enumerate(w)))

if __name__=='__main__': main()
