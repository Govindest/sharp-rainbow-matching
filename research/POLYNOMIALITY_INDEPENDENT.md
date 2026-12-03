# Independent audit of the eventual offset polynomials

## Statements and conventions

Let \(c(n,s,k)\) be the least **nonnegative** \(c\) for which the \(s\) strict inequalities
\[
|\mathcal F_i|>c+(i-1)n^{k-1},\qquad i=1,\ldots,s,
\]
guarantee one edge from each color, pairwise disjoint in the \(k\)-partite interpretation of \([n]^k\). For positive integers \(n,s,k\) with \(n\ge s\), this is the progression in Kupavskii–Popova's Problem 24 and Saengrungkongka's Open Question 1.3. Integer family sizes make the least real nonnegative \(c\) the same as the least integer one. Replacing strict inequalities by weak inequalities increases this least attainable offset by one when the predecessor is obstructed. In the exact-size formulation, a proposed offset agrees with its weak form whenever all the specified sizes are attainable, by trimming. Keep these conventions separate at vacuous sizes. [Kupavskii–Popova, Problems 24–25](https://arxiv.org/html/2502.03105v2#S8) · [Saengrungkongka, Open Question 1.3](https://doi.org/10.1016/j.ejc.2026.104432)

The proof below independently reconstructs the max–min formula, confirms eventual membership in \(\mathbb Z[n]\), and gives a smaller explicit stabilization bound. An elementary Hall argument suffices for the degree bound without invoking the published spread theorem. The same argument also handles polynomiality and degree for the separate **truncated** progression in Problem 25. The audit does not determine the coefficients of either general polynomial.

## Compression, trace and maximal lift

For one coordinate, shift from \(b\) down to \(a<b\) in every family at once. Replace an edge with value \(b\) by its \(a\)-version only when the latter is absent in that family. Cardinalities remain equal. Suppose a rainbow exists after the simultaneous shift but did not exist before it. At most one of its edges can be new, since all new edges have value \(a\) in that coordinate. Change the new edge back to its old \(b\)-version. If another selected edge already uses \(b\), its \(a\)-version was present in its own family before the shift, or it would not have stayed at \(b\). Replacing that edge by its \(a\)-version restores distinctness. No other coordinate changed. This constructs an old rainbow, a contradiction. Every effective shift strictly decreases the integer sum of the entries over all families, so applying effective shifts until none remain produces coordinatewise downsets. This is the published simultaneous shifting step, with a termination proof by a potential.

Write \(D_i=\mathcal F_i\cap[s]^k\) for the traces after shifting. Any rainbow in the ambient downsets can be ranked within each coordinate: replace the \(s\) distinct entries in that coordinate by \(1,\ldots,s\), preserving their order. The rank of an entry is at most its original value. This sends the rainbow to the trace. Conversely, a trace rainbow is also an ambient rainbow.

The maximal downset with trace \(D_i\) is the inverse image of \(D_i\) under componentwise clamping at \(s\). An ambient edge in a downset necessarily has its clamped edge in the trace. The proposed inverse image is a downset with exactly that trace, because clamping preserves the product order and fixes \([s]^k\). The rank argument therefore proves the inverse image is cross-dependent whenever the traces are. This reconstruction uses the same saturation phenomenon already visible in Saengrungkongka's maximal-counterexample proof. [Saengrungkongka, §3](https://arxiv.org/html/2508.07331v3#S3)

For \(t=n-s+1\), the size of the inverse image is
\[
F_{D_i}(t)=\sum_{x\in D_i}t^{|\{j:x_j=s\}|}.
\]
Each coordinate with \(x_j<s\) has one preimage, whereas an entry equal to \(s\) has \(t\) preimages. Fibers of distinct trace points are disjoint. Thus the exact untruncated formula is
\[
c(n,s,k)=\max_{D\ {\rm cross\text{-}dependent}}\ \min_{1\le i\le s}
\left\{F_{D_i}(t)-(i-1)(t+s-1)^{k-1}\right\}.
\]
The maximum is nonnegative because all colors may use the same \(s-1\) strips in one coordinate. The upper direction follows by shifting and enlarging a hypothetical obstruction. Every profile in the maximum gives an actual obstruction at all integer offsets below its adjusted minimum. At the adjusted minimum itself, a minimizing family misses the strict inequality by equality. This resolves the potential off-by-one.

## A sharper sufficient stabilization bound

Put \(P_{D,i}(t)=F_{D_i}(t)-(i-1)(t+s-1)^{k-1}\). Its trace coefficient at degree \(j\) lies between 0 and \(\binom{k}{j}(s-1)^{k-j}\). The difference of any two trace coefficients therefore has absolute value bounded by this same number, since the trace counts are nonnegative. A difference of the progression terms is a single integer multiple, of absolute value at most \(s-1\), of the binomial expansion of \((t+s-1)^{k-1}\). For all degrees \(j<k\), the coefficient of the difference \(P_{D,i}-P_{E,h}\) is bounded in absolute value by
\[
M(s,k)=\max_{0\le j<k}\big[\binom{k}{j}+\binom{k-1}{j}\big](s-1)^{k-j}.
\]
For any nonzero difference of degree \(d\ge1\), the leading term has absolute value at least \(t^d\), while the remaining terms are bounded by
\[
M(s,k)\sum_{j=0}^{d-1}t^j < t^d \qquad(t\ge M(s,k)+1).
\]
There is also a useful one-sided bound. For the trace difference, the sum of the coefficients of either sign in absolute value is at most \(s^k\). For the progression difference, all coefficients have the same sign and sum in absolute value to at most \((s-1)s^{k-1}\). Thus the total absolute weight of lower-degree coefficients opposing the leading sign is at most \(2s^k-s^{k-1}\). Those terms cannot cancel the leading term when \(t>2s^k-s^{k-1}\). Constant differences never change order.

For \(s,k\ge2\), every ranking therefore stabilizes for
\[
n\ \ge\ s+\min\{M(s,k),2s^k-s^{k-1}\}.
\]
This improves the previous sufficient bound \(4s^k+s\), without claiming optimality. At and beyond the displayed threshold the maximum and minimum can be taken lexicographically in coefficient vectors, from highest degree down. The answer is a single polynomial from the finite list. Translating \(t\) by the integer \(1-s\) preserves integer coefficients. This gives an exact finite algorithm rather than a practical evaluation at large \(s,k\).

## Degree independently of the spread bound

Put \(C=\binom{k}{2}(s-1)^2\). A saturated, non-full family with \(r\) strips has size at most \(r n^{k-1}+C n^{k-2}\). Indeed, cells with one prescribed entry below \(s\) lie in one of its strips. The others are covered by the \(C\) boxes prescribing two entries below \(s\). A cell with none would make the family full.

If \(|\mathcal F_i|>(i-1)n^{k-1}+C n^{k-2}\), every non-full color has at least \(i\) strips. On any subset of non-full colors, the largest index is at least its cardinality, so Hall gives distinct strips. Full colors use empty prescriptions. In each part, complete the prescribed distinct entries to \(s\) distinct entries. This is a rainbow. Thus the untruncated offset obeys \(c(n,s,k)\le C n^{k-2}\) for every \(n\ge s\).

For the lower bound choose \(s\) distinguished symbols spread over at least two parts. Put the tuples containing at least two distinguished symbols in the first color, and those containing at least one in each other color. Every rainbow would use at least \(s+1\) distinguished symbols, which is impossible. If the part sizes among the distinguished symbols are \(d_j\), the first color has \(E_2 n^{k-2}+O_{s,k}(n^{k-3})\) edges for \(E_2=\sum_{j<\ell}d_jd_\ell>0\). All the other adjusted sizes have positive degree-\((k-1)\) terms, so the first color limits the min for large \(n\). For \(k=2\) the first color has exactly \(d_1d_2\) edges. This is the published two-hit/one-hit mechanism with distribution across parts. Hence the eventual polynomial has degree exactly \(k-2\) for \(s,k\ge2\). The elementary upper coefficient \(C\) improves the published spread upper coefficient \(4(s-1)^2\) when \(k=2,3\), but says nothing about the exact general coefficient. The separately improved coloop constructions refine the lower terms. [Kupavskii–Popova, Claims 7–8 and Theorem 10](https://arxiv.org/html/2502.03105v2#S2) · [Coloop refinement](COLLOOP_REFINEMENT.md)

For \(s=1\), nonempty families give a rainbow, so \(c=0\). For \(k=1\), any family whose size exceeds \(i-1\) has size at least \(i\), and Hall gives the rainbow, so \(c=0\). If one extends the convention to \(n<s\), \(c=0\) since the last strict threshold is already at least \(n^k\). This extension is vacuous and is outside the trace proof's \(n\ge s\) range.

## The separate truncated progression

Write \(H=(s-1)n^{k-1}\), and \(\widetilde c(n,s,k)\) for the least offset in the thresholds \(\min\{c+(i-1)n^{k-1},H\}\). Suppose first that \(s,k\ge2\) and \(n\ge\max(s,C)\). At offset \(C n^{k-2}\), the first \(s-1\) roles can use the preceding strip argument, and only the last role can be reduced by the cap. Its size is \(>H\), so if non-full it has at least \(s-1\) strips. If there is any full role or if Hall holds for all roles, there is a rainbow. Otherwise every proper subset of the \(s\) roles satisfies Hall: subsets without the last role do so by the largest-index bound, and a subset with the last has size at most \(s-1\). Thus the full union has exactly \(s-1\) strips. The last family has an edge outside the union of those strips, since their union has size at most \(H\). Assign distinct strips to the first \(s-1\) colors by Hall, and fill in edges disjoint from this last edge. The prescribed vertices of the strips avoid all vertices of that edge, and \(n\ge s\) suffices to complete them. This proves \(\widetilde c\le Cn^{k-2}\), including finiteness in the stated range.

For each cross-dependent trace tuple take the adjusted minimum only over the colors with \(F_{D_i}(t)\le H\). These are the active colors. A color with size strictly above \(H\) satisfies its truncated inequality at every offset, while an active color requires its size to exceed the untruncated threshold. In the preceding range there is at least one active color in every cross-dependent tuple, because all sizes above \(H\) would imply a rainbow by the bound just proved. Shifting and saturated lift give the same exact maximum over these modified minima. The active set changes only where the sign of \(F_{D_i}(t)-H\) changes. These polynomials already occur as the role-\(s\) adjusted size of that trace ideal. The pairwise comparison bound, using also the zero polynomial from an empty first color, stabilizes all active sets and score orders. Consequently the truncated problem also has eventual integer polynomiality at the stated stabilization threshold or once \(n\ge\max(s,C)\), whichever is later. Because smaller truncated thresholds make a stronger claim, \(\widetilde c\ge c\), so the degree is also exactly \(k-2\). For \(k=1\) and \(n\ge s\) the same distinct-representative argument gives zero, and \(s=1\) gives zero in all dimensions. For \(n<s\) any truncated threshold with \(k\ge1\) is at least \(n^k\) in the last role, so the extension by zero is again vacuous.

This establishes a shared regularity theorem for Problems 24 and 25. It does not identify their coefficients or show that their polynomials agree. The active-role rule is particular to the truncated question. [Problem 25](https://arxiv.org/html/2502.03105v2#S8)

## Relation to rank and the neighboring cases

A saturated trace generates a finite union of full boxes, one per trace point, prescribing exactly the coordinates at levels below \(s\). These boxes lie in the saturated family by downward closure in all free coordinates. Taking unions of boxes with at most \(r\) prescribed vertices gives a projection, still cross-dependent. The discarded points are covered by at most \(\binom{k}{r+1}(s-1)^{r+1}\) rank-\((r+1)\) boxes and have cardinality at most that number times \(n^{k-r-1}\), for \(r<k\). Any system of boxes whose fixed sets are cross-dependent lifts without a rainbow, since disjoint fixed sets are both necessary and sufficient to choose disjoint edges from full boxes when \(n\ge s\).

It follows that the optimum among rank-at-most-\(r\) box configurations determines all coefficients of \(c(n,s,k)\) at degrees at least \(k-r\). The projected optimum differs from the full by at most the uniform discarded-box bound. Both optima are eventually integer polynomials by finite inclusion-exclusion and max–min comparison. For rank two the relevant box coefficient is the number of two-fixings meeting no singleton in that color, minus the number of cross-part singleton pairs. This independently recovers the rank-two formula. Rank three suffices for the linear coefficient of the three-family, four-part offset. Rank four is needed by this argument for its constant term. For four families, three parts the rank-two step gives slope five, but the additive constant lies at rank three. An exact higher-term attack can restrict attention to the rank-two optima because lexicographically inferior projected coefficients cannot be rescued by discarded lower-order boxes. [Rank-two reduction](RANK_TWO_REDUCTION.md) · [Four families, three parts](FOUR_THREE_LEADING.md) · [Three families, four parts](FOUR_PART_LOWER.md)

For unequal part sizes \(n_j\ge s\), the same compression and ranking proof works in the rectangular grid. The fiber of \(x\in[s]^k\) has size \(\prod_{j:x_j=s}(n_j-s+1)\). Thus any fixed vector of integral polynomial base thresholds admits a finite max–min formula for the common nonnegative additive offset, clipped below at zero. Along any fixed polynomial path of the part sizes this offset is eventually an integer polynomial, since substitution gives a finite list of one-variable polynomials. This is a further direct consequence of saturation. It does not establish one polynomial on the entire multivariate large-size domain.

## Priority and limits

I found the simultaneous shifting and the maximal saturation principle in the primary Saengrungkongka paper. The source does not explicitly extract a finite max–min arithmetic offset, the eventual polynomial or the rank hierarchy audited here. Kupavskii–Popova use rank-at-most-two spread approximations and give asymptotic upper and lower bounds. They separately pose the untruncated and truncated exact questions. The exact trace evaluation, explicit sign-stabilization bounds, and low-rank coefficient identity are deductions made here from those prior mechanisms. A reference search for the exact phrases and variants did not locate an earlier explicit polynomiality statement for these progressions. This establishes neither definitive publication priority nor a tractable uniform solution as \(s,k\) grow.
