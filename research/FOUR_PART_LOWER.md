# A stronger obstruction for three families and four or more parts

Let \(c(n,3,k)\) denote the least strict offset for the progression \(c+i n^{k-1}\), as in the published minimum-offset question. For every \(k\ge4\) and \(n\ge6\),
\[
c(n,3,k)\ \ge\ (3n^2-n-1)n^{k-4}.
\]
In particular the natural lift of the exact three-part offset, \((3n-2)n^{k-3}\), is too small, by at least \((n-1)n^{k-4}\).

## Families and the rainbow obstruction

Use four distinct coordinates \(V,U,W,Q\). Write \(v,u,w,q\) for their level-1 vertices, and \(w'\) for the level-2 vertex in coordinate \(W\). Other coordinates are unrestricted. Use three families \(A,B,C\):

- \(A\) consists of all tuples meeting at least two of \(v,u,w\), together with all tuples containing \(v,w',q\).
- \(B\) contains the full strip through \(v\). Outside that strip it consists of tuples containing one of the pairs \(uw,uw',uq,wq\).
- \(C\) is the union of the strips through \(v,u,w\).

There is no rainbow. Suppose a chosen tuple of \(A\) meets two of \(v,u,w\). A disjoint tuple from \(B\) must meet the remaining distinguished vertex, because each member of \(B\) meets at least one of the three. This leaves no disjoint tuple of \(C\). For an \(A\) tuple in the added box, a \(B\) tuple through \(v,w'\), or \(q\) intersects it. All the other \(B\) tuples contain both \(u\) and \(w\), and \(C\) still cannot complete the pair.

These are shifted families. In the added \(A\) box, lowering \(w'\) to \(w\) lands in the original two-hit family; in \(B\), lowering \(w'\) to \(w\) sends \(uw'\) to \(uw\). They are saturated under clamping at 3. The only full strip in \(B\) is \(v\), so the strip transversal matroid has the coloop \(v\). This locates the improvement outside the coloop-free theorem. [Strip-matroid bound](STRIP_MATROID.md)

## Exact size comparison

The two-hit part of \(A\) has size \((3n^2-2n)n^{k-4}\). New tuples in the added box must avoid \(u\), contributing \((n-1)n^{k-4}\). The size of \(A\) is therefore \((3n^2-n-1)n^{k-4}\).

For \(B\), after removing its \(v\)-strip, separate the possibilities in \(U,W,Q\). With both \(u,w\) there are \(n\) choices of \(Q\). With \(u\) and no \(w\), there are \(n\) choices when \(W\) equals level 2 and \(n-2\) further choices when \(Q\) equals level 1. With \(w\) and no \(u\), there are \(n-1\) choices, all with \(Q\) equal to level 1. This is \(4n-3\) choices in \(U,W,Q\), and \(V\) has \(n-1\) choices off its strip. Consequently
\[
|B|-n^{k-1}=(4n^2-7n+3)n^{k-4}.
\]
For \(C\), subtract the tuples avoiding \(v,u,w\) from the full cube to obtain
\[
|C|-2n^{k-1}=(n^3-3n^2+n)n^{k-4}.
\]
After subtracting \(|A|\), the adjusted surpluses for \(B\) and \(C\), in units of \(n^{k-4}\), are \(n^2-6n+4\) and \(n^3-6n^2+2n+1\). Both are positive for \(n\ge6\). The three families meet the lower size vector at offset \(|A|\) and have no rainbow, so the strict threshold, which fails at offset \(|A|-1\), is at least \(|A|\).

[Exact enumeration for four parts](../manuscript/replay/verify_coloop_witness.py) independently constructs the families, compares each cardinality with the displayed formulas, and checks disjoint triples with a bitset of compatible \(C\) tuples. The arbitrary-\(n,k\) proof is the box argument above. The obstruction does not establish the exact four-part upper cutoff.

[General coloop refinement and the four-family, three-part result](COLLOOP_REFINEMENT.md)
