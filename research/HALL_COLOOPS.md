# Hall obstruction for the rank-two leading coefficient

Use the notation of [RANK_TWO_REDUCTION.md](RANK_TWO_REDUCTION.md), with colors \(0,\ldots,s-1\). Let
\[
M_k(u)=\max_{\substack{u_1+\cdots+u_k=u\\u_j\ge0}}\sum_{a<b}u_a u_b.
\]
This is the edge count of the complete \(k\)-partite graph with \(u\) vertices and balanced part sizes. In particular \(M_3(u)=\lfloor u^2/3\rfloor\). If all colors besides color zero use singleton lists without a tight prefix, then any rank-two obstruction has at most \(M_k(s)\) two-vertex choices in color zero. For \((s,k)=(4,3)\), a leading coefficient above five therefore requires a specific Hall deficiency after deleting some vertex.

## Set-up

It suffices to examine an obstruction with no empty fixing sets and with \(L_0=\varnothing\). A full color \(i\) may be replaced by any \(i+1\) singleton vertices, because they are more restrictive than the empty fixing and the replacement color remains non-tight. There are \(k(s-1)\ge s\) available vertices. If color zero was non-tight, replace it by all valid two-vertex fixing sets containing one particular singleton from its original list. Each such pair is more restrictive than that original singleton, so admissibility is preserved. There are \((k-1)(s-1)\) such pairs. For the \((4,3)\) test this gives six pairs, so a putative obstruction with tight-color minimum at least six still meets that minimum after the replacement. For general \(s\) this replacement only preserves a proposed target that does not exceed \((k-1)(s-1)\).

For each \(1\le i\le s-1\), \(|L_i|\ge i\). The sets of representatives of the singleton lists \(L_1,\ldots,L_{s-1}\) form the bases of a transversal matroid \(T\) of rank \(s-1\) on \(V\). In fact Hall holds because any \(h\) lists include an index at least \(h\). A pair in color zero must intersect every such basis. Equivalently, it is a dependent pair in the dual matroid \(T^*\), since an independent pair in the dual extends to a dual basis, whose complement is a disjoint primal basis.

## Tight prefixes and pairs avoiding coloops

A vertex is a coloop of \(T\) exactly when deleting it destroys all systems of distinct representatives. Hall shows this is equivalent to belonging to the union of a tight subfamily of lists. If a subfamily of \(h\) lists has highest index \(i\), its union contains at least \(i\) vertices. Thus a tight subfamily must be the prefix \(1,\ldots,h\) and must satisfy \(|L_1\cup\cdots\cup L_h|=h\). The coloop set \(C\) is consequently the union of the largest tight prefix, or the empty set if none is tight. If the prefix is nonempty, \(C=L_h\).

The coloops of \(T\) are the loops of \(T^*\). Its dependent pairs avoiding those loops lie within parallel classes. If the nonsingleton parallel classes have sizes \(u_1,\ldots,u_m\), every dual basis uses at most one element of each class, so every primal basis uses at least \(u_j-1\) elements of class \(j\) and also uses all of \(C\). Hence
\[
\sum_{j=1}^m(u_j-1)\le s-1-|C|.
\]
Only cross-part pairs are eligible fixings. Thus the total number of allowed color-zero pairs avoiding \(C\) is bounded by \(\sum_j M_k(u_j)\le M_k(s-|C|)\). For the last inequality, merge balanced part vectors of lengths \(u,v\) by identifying one vertex in a common nonempty part. Every edge of both balanced complete multipartite graphs remains distinct, so \(M_k(u)+M_k(v)\le M_k(u+v-1)\). Iteration and monotonicity give the claimed bound.

In particular if \(s=4,k=3\) and there are at least six two-vertex fixings in color zero, there is a tight prefix. At most three of those pairs avoid \(C\) if \(|C|=1\), at most one if \(|C|=2\), and none if \(|C|=3\). These are consequences of the singleton lists alone. Proving the upper coefficient bound of five would require using the pair choices in the tight-prefix colors to rule out the remaining obstructions. The balanced example with distinguished part counts \((2,1,1)\) attains five. [Construction and parameters](FLAGSHIP_LITERATURE.md)
