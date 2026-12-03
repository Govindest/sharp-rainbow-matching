# Three families and four parts: the final rank-four obstruction

This note supplies the constant-term argument for the three surviving
nested double-tight branches in the four-part linear-coefficient report.
The preceding global case reduction still needs its independent replay.
Together these arguments give the candidate exact eventual value
\(3n^2-n-1\). The argument here leaves the finite crossover open.

## Setting

Use the report's notation. \(G_1=\{v\}\), \(G_2=\{v,u\}\). The three
first-family pairs form the legal triangle on \(v,u,x\). The residual
third-family pairs \(R\) form an x-star of at least four leaves. The
residual second-family pairs \(Q\) are the pairs \(uy\) with \(y\in Y\),
together with a collection \(D\) missing \(u\). There is exactly one
uncovered first-family triple \(E\) in the branches considered. Work
with the two low symbols in each part, as guaranteed by saturation.

Write primes for the other low symbol in a part and \(w,w'\) for the
two symbols in the fourth part. Every residual third-family pair avoids
\(u,v\), so the four star leaves must be exactly
\(v',u',w,w'\). Every uncovered first-family fixing set \(H\) must
contain \(v\) and miss \(u,x\). Indeed a fixing set off \(v\) must
contain \(u\); unless it already contains \(ux\), it must hit the four
star leaves (use second-family strip \(v\)), which cannot fit.
Any uncovered \(H\) therefore hits at most two star leaves, since
it misses \(v'\) and can use at most one of \(w,w'\).

There are consequently at least two star pairs avoiding \(H\),
with intersection just \(x\). Each \(uy\) with \(y\in Y\) and
\(y\ne x\) must meet \(H\): otherwise one of those two star pairs
would avoid both. Each member of \(D\) must meet \(H\) as well,
using third-family strip \(u\). These restrictions apply to
quadruples as well as triples.

## The three branches

1. **\(D=\varnothing\).** Here \(|Y|\ge3\). The unique triple \(E\)
   forces \(|Y\setminus\{x\}|=2\). Every uncovered fixing set contains
   \(E\). The two prescribed symbols cannot include \(u'\) because
   they are legal with \(u\). Thus \(E\) leaves one of the
   \(u,x\) parts free. The extra triple contributes exactly \(n-1\)
   beyond the triangle.

2. **\(\bigcap D=\{x\}\).** Every uncovered fixing set must contain
   all leaves of \(D\), at least two. The triple forces exactly two;
   hence all remaining fixing sets are covered by it. No leaf can be
   \(x'\), so again the added box contributes \(n-1\).

3. **\(D=\{xy\}\).** Now every uncovered fixing set contains
   \(S=(Y\setminus\{x\})\cup\{y\}\), and \(|Y|\ge2\).
   If \(|S|=1\), then \(Y=\{x,y\}\), so \(y\) is in the fourth
   part by the legality of \(uy,xy,E\). The only possibilities for
   \(E\) are \(vyu'\) and \(vyx'\). Every uncovered quadruple
   contains both of these triples as subsets, so it is covered by
   the one present. The gain is \(n-1\).
   If \(|S|=2\), every uncovered fixing set contains \(E\). The
   only way that its contribution could be \(n\) is
   \(S=\{u',x'\}\). Then \(y=u'\) by legality of \(xy\), and
   \(Y=\{x,x'\}\) by legality at \(u\) and \(|Y|\ge2\).
   In this exceptional arrangement, use the second family instead.
   Every residual second-family fixing set off \(u\) must contain
   \(x\) by testing first-family pair \(vx\) and third-family
   strip \(u\), and then it must contain \(u'\) by testing
   \(E=vu'x'\) with that strip. Such a set is covered by \(xu'\).
   A residual fixing set containing \(u\) is covered if it contains
   either \(x\) or \(x'\). Otherwise it is disjoint from \(E\)
   and would have to hit all three star pairs \(xv',xw,xw'\)
   individually. The last two require incompatible \(w,w'\), a
   contradiction. The three residual second-family boxes
   \(ux,ux',xu'\) are disjoint and each has \(n(n-1)\) tuples
   off \(v\), giving adjusted size \(3n^2-3n\).

Thus each of the remaining branches gives minimum adjusted size
at most \(3n^2-n-1\). The existing lower construction attains this
for \(n\ge6\). Finishing the all-\(n\) result requires checking the
branches discarded by eventual comparisons and the small part sizes.
