# Replacing forced strips in tight-prefix layers

This note proves a balanced leading-coefficient bound for all strip-list profiles with at most one tight prefix, including proper tight prefixes. It also proves that bound for multiple tight layers when every tight terminal role has sufficiently many residual pairs avoiding all forced strips. For one tight prefix of size at least \(k-1\), the balanced bound is exact eventually within that profile class. The remaining gap concerns residual pairs meeting strips in later tight layers.

## Set-up and Hall audit

Use zero-based colors \(0,\dots,s-1\) and the strip universe \(V=[k]\times[s-1]\). Work with the saturated trace and its fixing sets. For each color \(i>0\), its singleton list \(G_i\) has size at least \(i\) in any family sequence above the strict threshold \(i n^{k-1}\) for all sufficiently large \(n\). A full family may be treated as containing all strips. The transversal matroid of the nonzero colors has rank \(s-1\), by Hall. Any Hall-tight subset of \(j\) roles is the prefix \(1,\dots,j\), because its maximum index is at least \(j\), the union contains that index's list, and equality requires maximum index \(j\). Write \(H_j=\bigcup_{i=1}^jG_i\). At every tight prefix \(j\), \(H_j=G_j\) and \(|H_j|=j\). The union \(H=H_\ell\) of the largest tight prefix is precisely the set of coloops. A strip belongs to such a union if and only if deleting it violates Hall. This verifies the coloop characterization in the earlier notes. [Earlier Hall argument](HALL_COLOOPS.md)

Let \(0=j_0<j_1<\cdots<j_m=\ell\) be all tight prefixes, and \(H_0=\varnothing\). Call \(H_{j_a}\setminus H_{j_{a-1}}\) the \(a\)-th layer. For the roles \(j_{a-1}+1,\dots,j_a\), restrict their strips to this layer. Relative list \(i-j_{a-1}\) has size at least \(i-j_{a-1}\). A tight relative prefix would be a tight original prefix after adjoining \(H_{j_{a-1}}\). Since there is no intermediate tight prefix, every proper nonempty relative prefix is strict. The same largest-index argument gives strict Hall inequalities for all nonempty subfamilies of the layer roles excluding the terminal role \(j_a\). Thus for any \(h\) in that layer, the nonterminal roles of the layer can use distinct strips omitting \(h\).

The tail consists of roles \(\ell+1,\dots,s-1\) and their lists restricted to \(V\setminus H\). Its transversal matroid has rank \(r=s-1-\ell\) and no coloops. A tail basis joins the layer assignments to form a full assignment, and a full assignment necessarily uses all of \(H\) in the prefix. We extend the tail matroid to all of \(V\setminus H\) by treating unused strips as loops. Let \(M\) be its dual. This is loopless with rank deficiency \(r\). A collection of outside vertices is avoided by some tail assignment exactly when it is independent in \(M\). Choosing pairwise disjoint fixing sets then produces actual disjoint edges for \(n\ge s\). [Saturation and rank-two reduction](RANK_TWO_REDUCTION.md)

## A flat bound

Let \(P\) be a family of legal pairs in the ground set of a loopless matroid \(M\) of rank deficiency \(r\). Suppose that every \(p\in P\) is either dependent or satisfies \(q\in\operatorname{cl}_M(p)\), for a fixed element \(q\). Let \(C\) be the parallel class of \(q\). If every pair of \(P\) incident to \(C\) lies in a rank-\(d\) flat \(F\) containing \(C\), then
\[
|P|\le B_k(r+d).
\]

Indeed, a pair avoiding \(C\) consists of nonloops in \(M/q\) and is dependent there. If exactly one of its elements were in \(F\), its other element would belong to the closure of that element and \(q\), which is inside \(F\). Thus every pair is inside \(F\) or inside a parallel class outside \(F\) in \(M/q\). Such outside classes remain parallel and loopless in \(M/F\) since \(F\) is a flat. Their total size excess over one per class is at most \(r-(|F|-d)\), the rank deficiency of \(M/F\). Bound the inside pairs by \(B_k(|F|)\) and the outside classes of size \(u\) by \(B_k(u)\) each. The superadditivity \(B_k(a)+B_k(b)\le B_k(a+b-1)\) finishes the proof.

## Replacement and mixed-pair constraints

For the terminal role \(j_a\) of each layer, let \(P_a\) be its rank-two pairs entirely outside \(H\). Suppose
\[
|P_a|>B_k(s) \quad\text{for every layer }a. \tag{1}
\]
This condition is automatic in the leading-coefficient argument when there is just one tight prefix and the common adjusted leading coefficient exceeds \(B_k(s)\). With several prefixes, the guarantee on the pair count applies initially to pairs avoiding \(H_{j_a}\), which can also contain later forced strips. Condition (1) is an additional hypothesis in that case.

There are no singleton fixings in color zero. Any outside singleton can avoid a full strip assignment, because the tail has no coloops. For a singleton \(h\in H\), its layer can omit \(h\) by the Hall argument, using a pair from \(P_a\) for the terminal role. Such a pair can be chosen independent in \(M\): dependent legal pairs lie inside parallel classes and there are at most \(B_k(r+1)\) of them. A tail assignment avoiding the pair would complete a rainbow.

Now let \(Q_a\) be the set of outside endpoints of color-zero pairs \(\{h,q\}\) with \(h\) in layer \(a\). For any \(q\in Q_a\), every independent \(p\in P_a\) satisfies \(q\in\operatorname{cl}_M(p)\). If \(q\in p\) this is immediate. Otherwise, an independent union \(p\cup\{q\}\) permits a tail assignment avoiding it, and using \(p\) for the terminal role permits a strip assignment omitting \(h\) in its layer. That would complete a rainbow. If \(Q_a\) had rank two or higher, pick two independent elements of \(Q_a\). The closures of all independent \(p\in P_a\) would then be the same rank-two flat \(F\) containing those two elements. The flat bound gives \(|P_a|\le B_k(r+2)\le B_k(s)\), a contradiction. Therefore each nonempty \(Q_a\) lies in one parallel class \(C_a\).

Suppose layers \(a\) and \(b\) have mixed endpoints in distinct classes, and take \(q_a\in Q_a\), \(q_b\in Q_b\). Two pairs \(p_a\in P_a,p_b\in P_b\) can be chosen disjoint with four-element union independent in \(M\). To see this, put \(F=\operatorname{cl}_M(\{q_a,q_b\})\), a rank-two flat. For \(i=a,b\), let \(N_i\) consist of the outside-\(F\) endpoints of pairs of \(P_i\) incident to \(C_i\). Each \(N_i\) is nonempty by the flat bound at rank two. In \(M/F\) these neighbors are nonloops. If no two neighbors chosen one from each \(N_i\) were independent, all neighbors in \(N_a\cup N_b\) would belong to a single parallel class of \(M/F\). Every pair of \(P_i\) incident to \(C_i\) would then lie in the rank-three flat \(\operatorname{cl}_M(F\cup\{x\})\) for any \(x\) from that class. The flat bound would give \(|P_i|\le B_k(r+3)\le B_k(s)\), since two layers imply \(\ell\ge2\). Thus independent neighbors exist. Use their respective pairs incident to \(C_a,C_b\); replacing a representative by a parallel element preserves independence. Their union is independent in \(M\), as required.

Consequently there is no color-zero pair \(\{h_a,h_b\}\) between two such layers. If it existed, replacing both terminal roles by the chosen pairs and omitting \(h_a,h_b\) in the two layer assignments would complete a rainbow with a tail basis avoiding the four outside vertices.

## Counting the color-zero pairs

Call \(h\in H\) linked if it is an endpoint of a mixed color-zero pair. Group linked vertices by the unique parallel class of their layer's mixed endpoints. For every parallel class \(C\) of \(M\), form a block \(T_C\) consisting of \(C\) and the linked vertices assigned to it. The unlinked vertices of \(H\) stay separate. Color-zero pairs inside \(V\setminus H\) must meet every tail basis, so each lies inside one parallel class. Mixed pairs lie inside blocks. No color-zero pair joins linked vertices of different blocks by the preceding replacement argument. An unlinked vertex can be adjacent to other vertices of \(H\), and has no outside neighbors.

Here is the counting step even when the blocks use different parts. Merge two blocks \(T_1,T_2\), deleting one pivot chosen from their outside classes, and allow all cross-part edges after the merge. There is a choice of pivot deletion preserving or increasing the edge count. If pivots share a part, keep one pivot and its new cross-block edges supply all edges lost by deleting the other. If the parts are \(a,b\), respectively, and \(|T_1\cap b|<|T_1\cap a|\), delete the first pivot. The second pivot's new edges to remaining vertices of \(T_1\) have count \(|T_1|-1-|T_1\cap b|\), at least the count \(|T_1|-|T_1\cap a|\) lost. Otherwise \(T_1\) has a vertex in part \(b\). Delete the second pivot and use that vertex's new edges to replace all edges lost in \(T_2\). Remain free to keep the surviving pivot for the next merge. No old edges to unlinked vertices of \(H\) are lost, because every deleted pivot is outside \(H\).

The merged block and unlinked vertices have total size
\[
\ell+1+\sum_C(|C|-1)\le \ell+1+r=s.
\]
Allowing every cross-part edge at the end gives at most \(B_k(s)\) color-zero pairs. As color zero has no empty or singleton fixing, higher fixing cells contribute only \(O_{s,k}(n^{k-3})\). This proves the leading upper bound under (1). In particular a counterexample to the general balanced leading coefficient must have several tight prefixes and a terminal role for which every leading-order choice of rank-two residuals uses later forced strips in sufficient quantity to leave at most \(B_k(s)\) pairs outside all forced strips.

## Exact eventual bound for one prefix of size at least \(k-1\)

Suppose there is exactly one tight prefix of size \(\ell\ge k-1\) with \(k\ge3\), and all adjusted family sizes exceed the balanced construction \(W_k(n,s)\). Write \(e(U)\) for the number of cross-part pairs in \(U\). The union of strips of \(H\) has size \(\ell n^{k-1}-e(H)n^{k-2}+O_{s,k}(n^{k-3})\). Removing that union from role \(\ell\) forces at least \(B_k(s)+e(H)\) outside pairs for sufficiently large \(n\), since a deficit of one pair would lose an entire \(n^{k-2}\) term. As \(\ell\ge2\), \(B_k(r+2)<B_k(s)\), so the same flat argument makes \(Q\) rank at most one and the counting bound still applies.

If color zero has fewer than \(B_k(s)\) pair cells its size is eventually less than \(W_k(n,s)\), by the one-pair gap. Otherwise equality in the pair bound forces a single parallel class \(C\) of size \(s-\ell=r+1\) containing the mixed outside endpoints. Indeed, count pairs contained in \(H\cup C\) and pairs in each remaining parallel class separately. Strict superadditivity for two positive deficits when \(k\ge3\) rules out any other nonsingleton class. Zero mixed endpoints would instead give at most \(B_k(\ell)+B_k(s-\ell)<B_k(s)\). At equality \(S=H\cup C\) is balanced. The sole class \(C\) uses all tail dual deficiency, so the other elements are free dual singleton classes and every \(r\)-subset of \(C\) is a tail basis.

Let \(d_i\) be the number of vertices of \(S\) in part \(i\), \(h_i\) the number of vertices of \(H\) there, and \(c_i=d_i-h_i\). Independent pairs from \(P\) all contain one vertex of \(C\), since they span any one of the mixed outside endpoints and the remaining elements are free. The dependent pairs are at most \(e(C)\). Thus there are at least
\[
B_k(s)+e(H)-e(C)=\ell s-\sum_i h_i d_i
\]
independent residual pairs. If a color-zero cell meets \(H\) exactly once in part \(j\), and avoids \(C\), its remaining fixed vertices cover at most \(\sum_{i\ne j}(|C|-c_i)=(k-2)|C|+c_j\) such pairs. Write \(D=\lceil s/k\rceil\). The difference is at least
\[
(\ell-k+2)s+(k-2)\ell-(\ell+1)D+1>0.
\]
The expression increases with \(\ell\), and at \(\ell=k-1\) it is at least \(-(k-1)+(k-2)(k-1)+1>0\). Therefore some independent residual pair avoids the cell, giving a rainbow by releasing its unique \(H\) vertex. A cell missing \(H\) must meet at least two vertices of \(C\) to obstruct an original strip assignment. Every color-zero cell therefore meets at least two vertices of \(S\). Containment in the balanced two-hit family contradicts the strict surplus above \(W_k(n,s)\).

For three parts this exact conclusion applies to every single tight prefix of size at least two, including proper prefixes. A tight prefix of size one can genuinely alter the eventual constant, as the known lower constructions demonstrate. [Coloop refinements](COLLOOP_REFINEMENT.md)
