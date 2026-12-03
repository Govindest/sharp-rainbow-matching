# A transversal-matroid bound for three or more parts

For fixed \(s\ge2\) and \(k\ge3\), let \(B_k(s)\) be the number of edges of the balanced complete \(k\)-partite graph on \(s\) vertices. Thus, if \(s=ku+r\) with \(0\le r<k\), then
\[
B_k(s)=\frac{s^2-(k-r)u^2-r(u+1)^2}{2}.
\]
For \(k=3\) this is \(\lfloor s^2/3\rfloor\).

Let \(A_0,\ldots,A_{s-1}\subseteq[n]^k\) be coordinatewise shifted and saturated under clamping at \(s\). Suppose there is no rainbow matching, that \(|A_i|>i\,n^{k-1}\) for \(i\ge1\), and that \(n\ge\max(s,\binom{k}{2}(s-1)^2)\). A **strip** prescribes one coordinate to have one specified value in \([s-1]\) and leaves all others unrestricted. Let \(G_i\) be the set of strips contained in \(A_i\). On the ground set \(G_1\cup\cdots\cup G_{s-1}\), take the transversal matroid of the strip families \(G_1,\ldots,G_{s-1}\).

**Theorem.** If this transversal matroid has no coloops, then
\[
|A_0|\le B_k(s)(n-s+1)^{k-2}+
     \binom{k}{3}(s-1)^3 n^{k-3}.
\]
Consequently the leading upper coefficient in this regime is \(B_k(s)\). A balanced distinguished-vertex construction attains that coefficient, with a coloop-free strip matroid.

## Proof

A saturated cell fixes some coordinates at specified levels below \(s\), and allows all other coordinates to range over \([s,n]\). A cell present in a shifted saturated family implies the entire box with those fixed coordinate values. Indeed, the free coordinates of the cell may all be \(n\), and downward closure supplies arbitrary smaller values. A cell with zero fixed coordinates implies the whole cube. If \(A_i\) has fewer than \(i\) strips, cases with fewer than two fixed coordinates are covered by at most \(i-1\) strips. The remaining cells are covered by the \(\binom{k}{2}(s-1)^2\) boxes fixing two coordinates. This would bound \(|A_i|\) by \((i-1)n^{k-1}+\binom{k}{2}(s-1)^2n^{k-2}\le i n^{k-1}\). Thus \(|G_i|\ge i\).

The strip families have a system of distinct representatives by Hall: any nonempty subset of the indices has largest index at least its cardinality, and its union contains that largest-index family. The transversal matroid therefore has rank \(s-1\), and its bases are exactly the sets of strips admitting a full assignment to roles \(1,\ldots,s-1\).

Whenever a cell of \(A_0\) has no fixed-level symbol in such a base, the box for that cell and the \(s-1\) assigned strips make a rainbow. In each coordinate the prescribed values are distinct, and there are at least \(s\) values available to fill the unprescribed entries. Thus the set of symbols in a cell of \(A_0\) hits every base. It cannot be empty. A singleton hitting every base is a coloop, so there is no one-fixing cell. For a two-fixing cell, both symbols must be in the ground set: otherwise the other symbol is a coloop. Because \(A_0\)'s two symbols meet every base, they are contained in no dual base, hence form a dependent pair of the dual matroid. The dual has no loops, so the pair lies in a dual parallel class. Only pairs at distinct coordinates can occur as cells.

Let the sizes of the dual parallel classes be \(q_1,\ldots,q_m\). The dual rank is at most \(m\), so
\[
\sum_{j=1}^m(q_j-1)\le |G_1\cup\cdots\cup G_{s-1}|-\operatorname{rank}(M^*)=s-1.
\]
Within a class of size \(q\), the maximum number of pairs on distinct coordinates is \(B_k(q)\), attained by balancing the counts across coordinates. Also \(B_k(z+1)-B_k(z)=z-\lfloor z/k\rfloor\) for \(z\ge0\). Therefore \(\phi(t)=B_k(t+1)\) is nondecreasing with nondecreasing increments and \(\phi(0)=0\). For nonnegative integers \(a,b\) this gives \(\phi(a+b)-\phi(a)\ge \phi(b)-\phi(0)\). It follows that \(\sum_jB_k(q_j)\le B_k(s)\).

Each two-fixing cell contributes \((n-s+1)^{k-2}\) tuples. Cells with at least three fixed coordinates are covered by \(\binom{k}{3}(s-1)^3\) boxes fixing three coordinates, each of size \(n^{k-3}\). The displayed bound follows.

For equality of the leading coefficient, distribute \(s\) distinguished vertices over the \(k\) parts as equally as possible. Let \(A_0\) contain the edges hitting at least two distinguished vertices, and the other \(A_i\) contain those hitting at least one. Vertices may be placed at the lowest levels to give shifted saturated families. Each \(G_i\), for \(i\ge1\), is the full set of \(s\) distinguished strips, so the transversal matroid is uniform of rank \(s-1\) on \(s\) elements. There is no rainbow because it would use at least \(s+1\) distinguished vertices. The leading coefficient of \(|A_0|\) is \(B_k(s)\); for fixed parameters and large \(n\), this family limits the common progression offset. [Balanced construction](GENERAL_OFFSET.md)

This argument gives coefficient \(5\) for four colors and three parts, coefficient \(3\) for three colors and four parts, and coefficient \(\lfloor s^2/3\rfloor\) for arbitrary \(s\) with three parts, under the coloop-free hypothesis. Coloops are a genuine unresolved regime of this method. In their presence, a single forced strip can hit all full strip assignments, and the classification of two-element blockers no longer bounds the number of cells through that strip. A general proof must use the extra surplus families outside forced strips or otherwise replace the strip-only transversal matroid.

## Exact eventual bound in the coloop-free regime

Let \(W_k(n,s)\) be the number of tuples meeting at least two of the \(s\) balanced distinguished vertices. Let \(R=\binom{k}{3}(s-1)^3\). Under the same coloop-free hypotheses, for
\[
n\ge \max\!\left(s,\binom{k}{2}(s-1)^2,\ R+2\binom{s}{3}\right)
\]
one has \(|A_0|\le W_k(n,s)\). For all sufficiently large \(n\) the balanced construction attains this bound and is valid for the common progression. In particular the leading examples give the exact eventual bounds \(5n-4\) for four colors and three parts, and \(3n^2-2n\) for three colors and four parts, within this regime.

To see this, first suppose there are at most \(B_k(s)-1\) two-fixing cells. Their contribution and the three-fixing box bound give
\[
|A_0|\le (B_k(s)-1)n^{k-2}+R n^{k-3}.
\]
On the other hand, \(W_k(n,s)\ge B_k(s)n^{k-2}-2\binom{s}{3}n^{k-3}\). Each edge meeting \(r\) distinguished vertices contributes \(\binom r2-2\binom r3\) to the truncated count that gives this lower bound. The contribution is \(0\) when \(r<2\), \(1\) when \(r=2,3\), and nonpositive when \(r\ge4\). The truncated count is therefore no bigger than \(W_k(n,s)\), and the claimed threshold on \(n\) compares the two bounds.

It remains that the number of two-fixing cells reaches \(B_k(s)\). For \(k\ge3\) the previous superadditivity is strict when both arguments are positive. Indeed, the first increment on the interval starting at \(a\ge1\) is \(a+1-\lfloor(a+1)/k\rfloor\ge2\), whereas the first increment at zero is \(1\). All further increments are nondecreasing. Thus equality requires a single nontrivial dual parallel class, of size \(s\), with a balanced distribution across the coordinates. In this equality case the number of parallel classes is the rank of the dual matroid. A set of one representative per class is therefore a dual basis. By parallelism, every basis must pick exactly one element per class, so any singleton class would be a dual coloop and an original loop. The original transversal matroid has no loops, since every strip in its ground set belongs to at least one \(G_i\). Consequently the ground set is exactly that one parallel class, and the original matroid is uniform of rank \(s-1\) on the \(s\) distinguished strips. To hit every original base, any cell of \(A_0\) must fix at least two of those strips, proving containment in the balanced two-hit family and finishing the bound.

## Tight prefixes and a first coloop regime

For every \(j\), write \(H_j=\bigcup_{1\le i\le j}G_i\). Any Hall-tight nonempty index set is a prefix \([j]\) with \(|H_j|=j\): its largest index bounds the size of the union below, and is at least the size of the index set, so equality forces that prefix. A strip is a coloop precisely when deleting it causes a Hall failure. Equivalently it belongs to one of these tight prefix unions. Thus the coloops are exactly \(H_\ell\) for the largest tight prefix \(\ell\), and \(G_\ell=H_\ell\) since \(|G_\ell|\ge\ell\). The tail strip families after deleting \(H_\ell\) have rank \(s-1-\ell\) and no coloops, since a tail SDR together with any prefix SDR is a full SDR. This identifies the surplus from role \(\ell\) outside all forced strips as a source of two-fixing cells that can replace a forced strip in a rainbow.

Suppose now \(s\ge3\), \([s-1]\) is tight, and every shorter nonempty prefix is strict. Put \(H=H_{s-1}\). Let all the sizes satisfy \(|A_i|>i n^{k-1}+W_k(n,s)\) and assume the same lower bound on \(n\) as in the previous section. Let \(P\) be the collection of two-fixing cells of \(A_{s-1}\) whose fixed symbols avoid \(H\). Removing the entire strips of \(H\) leaves more than \(W_k(n,s)\) edges and no one-fixing cells. By the comparison for a deficit of one pair, \(|P|\ge B_k(s)\).

Every cell of \(A_0\) meets \(H\), since any full strip assignment uses exactly \(H\). Any \(v\in H\) can be omitted by a strip assignment for roles \(1,\ldots,s-2\), by applying Hall after deleting \(v\) and using that every shorter prefix is strict. A singleton cell of \(A_0\) with symbol \(v\) would thus complete with such an assignment and any residual pair in \(P\). For the same reason, for every mixed two-fixing cell \(\{v,q\}\) of \(A_0\), where \(v\in H\) and \(q\notin H\), all \(P\) pairs contain \(q\). Since there are at least two \(P\) pairs, there is at most one such external \(q\) among all mixed cells. Hence all two-fixing cells of \(A_0\) lie in one set \(H\cup\{q\}\) of at most \(s\) symbols, and their number is again at most \(B_k(s)\). This proves the same leading bound in this tight-prefix regime.

If \(B_k(s)\ge k\), the conclusion in this regime also holds with the exact eventual bound \(W_k(n,s)\). A deficit of one pair is settled by the previous comparison. If the count is \(B_k(s)\), the set \(H\cup\{q\}\) is balanced, and \(P\) consists of at least \(k\) distinct pairs all containing \(q\). An \(A_0\) cell that hits \(H\) just once but misses \(q\) can use at most \(k-1\) external symbols, so one of these \(P\) pairs avoids all its symbols. This would produce a rainbow using the prefix assignment omitting its unique symbol in \(H\). Thus \(A_0\) is contained in the balanced two-hit family. For three parts and \(s\ge3\), the condition \(B_k(s)\ge k\) always holds. This argument leaves multiple tight prefixes and proper nonempty maximal tight prefixes open.
