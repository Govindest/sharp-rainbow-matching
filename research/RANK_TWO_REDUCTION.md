# Exact leading coefficient from one- and two-vertex links

For each fixed \(s,k\ge2\), let \(c(n,s,k)\) be the strict offset in Kupavskii–Popova's Problem 24. The coefficient of \(n^{k-2}\) in its eventual polynomial can be expressed by a finite optimization on sets of at most two distinguished vertices. This gives a structural target for arbitrary \(s\) when \(k=3\), for three colors in any number of parts, and for the unrestricted question in the regime where \(s,k\) are fixed and \(n\) grows.

## Box configurations

Let \(V=[k]\times[s-1]\), partitioned by the first coordinate. A fixing set contains at most one vertex from each part. A box \(B_n(P)\) prescribes the entries in \(P\subseteq V\) and leaves every other coordinate free. Choose one collection \(\mathcal P_i\) of fixing sets of size at most two for each zero-based color \(i=0,\ldots,s-1\). Include the empty fixing set as an option. Call the configuration admissible if it has no choice of pairwise disjoint fixing sets, one per color. For \(n\ge s\), admissibility is exactly the absence of a rainbow among the families \(\bigcup_{P\in\mathcal P_i} B_n(P)\). In one direction disjoint chosen edges imply disjoint fixing sets. In the other, in each coordinate the prescribed entries of a disjoint choice are distinct, and the at most \(s\) edges can be completed by filling in unused entries.

If \(\emptyset\in\mathcal P_i\) the entire family is unrestricted. In every other color write \(L_i\) for the set of singleton fixings and write \(Q_i\) for the two-element fixings that avoid \(L_i\). A pair meeting \(L_i\) contributes no new edges. Put \(e_i=|\{\{v,w\}\subset L_i:v,w\text{ belong to distinct parts}\}|\). The size polynomial of the color begins

\[
|L_i| n^{k-1}+(|Q_i|-e_i)n^{k-2}+O_{s,k}(n^{k-3}).
\]

Two compatible distinct strips intersect in \(n^{k-2}\) points. A pair box that avoids \(L_i\) intersects every strip and every distinct pair box in a box with at least three fixings, or has empty intersection. For \(k=2\) every compatible intersection with three fixings is impossible, so the same expansion holds with zero error.

## Optimization theorem

Retain only admissible configurations in which every non-full color has \(|L_i|\ge i\). Call a non-full color tight if \(|L_i|=i\). Then the leading coefficient is

\[
\max_{\text{retained configurations}}\ \min_{\text{tight }i} (|Q_i|-e_i).
\]

The minimum has a nonempty domain. If every color were full or strictly above its strip requirement, the boxes would yield adjusted minimum of order \(n^{k-1}\), contradicting the published sufficient bound \(O_{s,k}(n^{k-2})\). At least one retained configuration exists: give every color the same \(s-1\) mutually exclusive strips in one coordinate. Its minimum is zero. The expansion shows that every retained configuration gives a lower bound whose leading coefficient is its tight-color minimum.

For the converse use simultaneous compression and trace saturation on \([s]^k\). Every saturated family is a union of the boxes read from its trace: prescribe just coordinates with levels strictly below \(s\), and extend the other coordinates by saturation and downward closure. Discarding boxes of size at least three changes each size by at most \(s^k n^{k-3}\). The projected families are still rainbow-free. A configuration with some non-full \(|L_i|<i\) cannot attain the ambient maximum for large \(n\), because that role has a negative term of order \(n^{k-1}\) and the maximum is nonnegative. Retained configurations therefore give a matching upper bound to degree \(k-2\). There are only finitely many for fixed \(s,k\), so the error is uniform. [Published shifting and saturation](https://arxiv.org/html/2508.07331v3#S3) · [Published sufficient bound](https://arxiv.org/html/2502.03105v2#S3)

For three parts the reduced problem uses one-vertex lists and bipartite links between the parts. The discarded all-fixed boxes can affect the additive constant, which the leading reduction does not resolve. For four colors and three parts the balanced \((2,1,1)\) obstruction gives coefficient at least five; the optimization gives an exact target for the matching upper bound. For three colors and four parts the strip-link proof gives coefficient three, with the exact finite-\(n\) function still unresolved. A configuration can depend on \(s,k\), so the argument does not give a useful uniform bound when these parameters grow with \(n\). This is an exact asymptotic reduction following the published reductions, and wider priority remains under review. [Balanced lower construction](GENERAL_OFFSET.md) · [Three-color strip-link proof](support/three-color-strip-links.md)
