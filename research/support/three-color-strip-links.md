# Structural rainbow cutoff (three colours)

## RESULTS

**[PROVED] Exact structural theorem.** For every integer n≥6, if A,B,C⊆[n]^3 have respective sizes strictly greater than 3n−2, n²+3n−2, 2n²+3n−2, then they have a rainbow (one tuple from each family with distinct entries in every coordinate). The strict offset 3n−2 is best possible, so the least exact-size offset is 3n−1. The proof below does not enumerate ideals, matchings or orders.

**[PROVED] Arbitrary dimension extension.** For fixed k≥3 let E_k(n) be the greatest integer d for which a rainbow-free triple in [n]^k has sizes at least d, n^{k−1}+d, 2n^{k−1}+d. For n≥4·binom(k,2),

(3n−2)n^{k−3} ≤ E_k(n) ≤ 3n^{k−2}+8·binom(k,3)n^{k−3}.

In particular the sharp leading coefficient is 3 for every fixed k. The upper bound uses the same pair-link inequality in all dimensions, not an enlarged trace scan.

### Common setup

**[PROVED] Compression and boxes.** Simultaneously in all colours, in one coordinate move level q to p<q whenever the p-counterpart is absent in the same family. Sizes are preserved. A rainbow newly created uses just one moved tuple (they all use p); undo its move. If another chosen tuple used q, move it to p: its counterpart existed before the shift, since it stayed at q. This yields an old rainbow. Effective shifts decrease the total sum of coordinates, so we reach downsets. Now pull each trace on [3]^k back under coordinatewise clamping to 3. This enlarges the families and preserves rainbow avoidance: the three entries of a hypothetical rainbow in each coordinate can be replaced by their ranks, which are at most their clamped entries. By downward closure the ranked tuples lie in the old traces.

Partition the saturated cube into cells with a coordinate fixed at 1, fixed at 2, or free on [3,n]. A fixing (i,e), e∈{1,2}, specifies coordinate i at level e; call its strip the whole plane satisfying that fixing (a hyperplane for k>3). Identify a cell with its set of fixings. Its presence implies the full box with those fixings by downward closure. A pair means a two-fixing cell. Three boxes with pairwise disjoint fixing sets give a rainbow: in each coordinate their prescribed entries are distinct, and there are enough values to fill unprescribed entries. This rule works also for an individual point, interpreted as fixing all of its entries, even those ≥3. In particular, for boxes in two colours with disjoint fixing sets, every point of the third colour must hit one of those fixings. After deleting strips, exactly the cells omitting their fixings survive. Two distinct strips intersect in at most n^{k−2} points.

### Entry into the plane regime, k=3

**[PROVED]** Suppose for contradiction the sizes are at least d,n²+d,2n²+d for some d>3n−2. A full C already has at least two strips. A nonfull C with at most one strip has at most n²+8(n−2)+4 points: remove its strip if present (otherwise remove an arbitrary level-1 strip), leaving at most eight pairs and four corners; if there is no strip, the removed part is still at most n². This is less than 2n²+3n−2 because n²−5n+10>0. Thus C contains at least two strips. If B has none, it has at most 12(n−2)+8=12n−16 points. For n≥7 this is at most n²+3n−2, since the difference is (n−7)(n−2). At n=6, even one missing pair gives at most 11·4+8=52=n²+3n−2. So B in this case has every pair. For a strip v of C and a point a of A outside v, choose a B pair on the other two coordinates with each fixed level in {1,2} different from the corresponding entry of a. These two boxes and a give a rainbow. Hence A lies in both of two distinct C strips, giving |A|≤n, impossible. We can therefore choose a B strip v and a distinct C strip w.

### Strip-link argument, k=3

**[PROVED]** Write D=C\(v∪w); both |D| and |B\v| exceed 3n−2, by subtracting the areas of the strips. A family with no zero- or one-fixing cells and at most two pairs has size at most 2(n−2)+8≤3n−2. A remainder after deleting at least one strip at level 1 or 2 has at most four three-fixing cells; with no zero- or one-fixing cell it must have at least **four** pairs to exceed 3n−2, since 3(n−2)+4=3n−2.

A contains no strip: a strip of A must be v or w by completion with the given strips. If w, D completes with A's w and B's v. If v, B\v lies in w, and B cannot contain w since D is nonempty. Thus B\v would have at least four pairs {w,s}. Each forces D⊆s, and two distinct s imply |D|≤n. This excludes a strip in A, hence also a zero-fixing cell. A therefore has at least three pairs.

Each A pair omitting v contains w. Such a pair {w,p} forces D⊆p by completion with B's v; there can be at most one such p since |D|>n. Set T={t:{v,t} is an A pair}, and U=T\{w}. Then |T|≥2 and |U|≥1. Any B cell omitting v,w has fixing set containing U: otherwise it completes with the A box {v,t} for a missing t∈U and C's strip w.

*Case |U|≥2.* B has no strip other than v,w by that cell constraint; it cannot have w either, since completion with {v,t} forces D to hit every t∈U. So B\v has at least four pairs, with at most one omitting w (it must equal U). Let L={s:{w,s} is a B pair omitting v}; |L|≥3. A cell of D with fixing set Q satisfies the link inequality

    U ⊆ Q ∪ {s} for every s∈L\Q.

Indeed, for any t∈U\(Q∪{s}), the A pair {v,t}, the B pair {w,s}, and Q are disjoint. If |Q|≤1, intersect the constraints for two distinct s to get U⊆Q, impossible. Hence D needs four pairs. Yet for any pair Q, there is some s∈L\Q, so |U\Q|≤1. If |U|≥3, there can be at most three such Q (only pairs of U with |U|=3 qualify). If |U|=2, either Q=U or Q misses one u∈U, in which case L\Q⊆{u} forces |L|=3 and Q=L\{u}. Again there are at most three, contradiction.

*Case |U|=1.* Write U={u}. A's pairs are exactly {v,w}, {v,u}, {w,p}, with D⊆p. Every A point hits v or w. Every A point outside v also hits p: it must intersect all of D by completion with B's v, but if it misses p it can intersect at most 2n points of the strip p (at most n for each other coordinate). Here |D|>3n−2≥2n.

If p≠u, B cannot have w (complete with {v,u}), nor a strip other than v,w (the cell constraint allows only u, and completion with {v,w} applies). In each case we would get D⊆u∩p. Thus B\v needs four pairs. A B pair S omitting v,w contains u and, by completion with {v,w}, forces D to hit S. Since D⊆p and |D|>2n, S contains p. There is only one such candidate. A B pair {w,s} omitting v with s∉{u,p} forces D to hit u or s by completion with {v,u}, again bounding |D| by 2n. There are at most two candidates containing w, a contradiction.

If p=u, A's three pairs form a triangle on distinct coordinates; all levels are 1, since lowering a level-2 fixing in a pair gives a fourth pair on the same two coordinates. The three full lines have union of size 3n−2. There is an additional point a of A, which hits v but neither w nor u, as any A point outside v hits both w and u. It cannot lie in a pair cell, so it is a corner with fixings v,w',u', where the primes denote level 2 in the respective coordinates. If B has w, completing with a forces D⊆w' (D⊆u and omits v,w), impossible. Any B point outside v,w hits u by completion with {v,u} and the C strip w; it also hits w' or u' by completion with a and w, hence hits w'. Consequently B\(v∪w) has at most one pair and no strip, and B\v needs at least three pairs {w,s}. For s distinct from u,u', this pair is disjoint from a's fixings (s cannot be v, cannot use w's coordinate, and cannot be u'). Completing with a forces D to hit w' or s, bounding |D| by 2n because D⊆u. Thus only two candidates for s remain, the final contradiction.

### Extension to all fixed dimensions

**[PROVED]** Let R=8·binom(k,3)n^{k−3}. The union of cells with at least three fixings is covered by the boxes prescribing levels in {1,2} on three distinct coordinates, of which there are 8·binom(k,3), each of size n^{k−3}. In any remainder with no zero- or one-fixing cells, size greater than 3n^{k−2}+R requires at least four pairs. Suppose d exceeds this bound and n≥4·binom(k,2). A nonfull family without strips lies in the union of the boxes prescribing levels in {1,2} on two coordinates, and so has at most 4·binom(k,2)n^{k−2}≤n^{k−1} points. For a nonfull family with just one strip, the same covering holds outside that strip, so its size is at most n^{k−1}+4·binom(k,2)n^{k−2}≤2n^{k−1}. The full cube has all strips. Thus B has a strip v and C has a distinct strip w. Both B\v and D=C\(v∪w) exceed 3n^{k−2}+R.

Now apply the strip-link argument with n^{k−2} in place of n for intersections of strips and the four-pair requirement just proved. Explicitly, A cannot have a strip other than v,w by completion, and w contradicts D≠∅. If A has v, B\v lies in w but B cannot have the entire w strip. Its four pairs {w,s} force D into two distinct strips. Thus A has no strip and has at least four pairs. At most one omits v, since each would have the form {w,p} and force D⊆p. So |T|≥3 and |U|≥2 automatically. The exact same completion inequality U⊆Q∪{s} for s∈L\Q applies, with |L|≥3: B has no strip except v, as any other but w would have to contain U as its fixing set, and w would force D into all strips in U. Of the four pairs of B\v at most one equals U and the rest contain w. The link inequality rules out cells of D with ≤1 fixing and permits at most three pairs by the set argument above, contradicting the four-pair requirement. This proves the upper bound independently of the number of possible pairs in dimension k.

**[PROVED] Sharp witness and conventions.** In the first three coordinates let A require at least two 1s, and B=C at least one 1. Leave all other coordinates unrestricted. A rainbow would require four 1s in three coordinates. The sizes are (3n−2)n^{k−3} and, for both B and C, (3n²−3n+1)n^{k−3}. The latter minus [2n^{k−1}+(3n−2)n^{k−3}] is (n²−6n+3)n^{k−3}≥0 for n≥6. Hence this witnesses the exact k=3 result and the general lower bound. Integer strict inequalities at d are equivalent to lower bounds at d+1, and lower bounds are equivalent to feasible exact sizes by trimming. This explains the unit difference in the k=3 cutoffs.

## OBSTRUCTIONS

**[COND]** The supplied small-n cutoffs at 3,4,5 still rely on the independently replayed finite certificate in the context; this report supplies a structural proof of the entire n≥6 ray, not a new small-n proof. **[PROVED]** The extension's coarse cell bound leaves an order-n^{k−3} gap; the displayed inequalities do not establish an exact formula for k>3. Four colours are not needed for this extension and are not analyzed here. **[EMP]** arXiv API searches (keywords and identifier) returned no results; no claim of novelty or published status is made.

## NEXT STEPS

**[SPEC]** Classify the high-fixing cells when the strip-link argument caps a remainder at three pairs, to determine whether the exact lifted correction −2n^{k−3} persists. Separately seek short certificate families for n=3,4,5 instead of repeating the verified scan.
