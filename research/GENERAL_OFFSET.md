# The offset for fixed numbers of colors and parts

Let $n\ge s\ge2$ and $k\ge2$. In the strict convention of Kupavskii–Popova Problem 24 and Saengrungkongka Open Question 1.3, write $c(n,s,k)$ for the least nonnegative integer offset such that families of sizes greater than $c+(i-1)n^{k-1}$ have a rainbow matching. Here the two references share the same question. [Problem 24](https://arxiv.org/html/2502.03105v2#S8) · [Open Question 1.3](https://doi.org/10.1016/j.ejc.2026.104432)

## Effective eventual polynomial

Apply simultaneous shifting in every coordinate. It preserves all family sizes and the absence of rainbow matchings. For downsets, ranking the $s$ distinct entries of any rainbow in each coordinate shrinks it into the trace on $[s]^k$. If the trace is $D_i$, the largest ambient downset with that trace is its pullback under coordinatewise $x\mapsto\min(x,s)$. A rainbow in that pullback also ranks into the trace. These steps use the published shifting and saturation reductions. [Saengrungkongka, §3](https://arxiv.org/html/2508.07331v3#S3)

Put $t=n-s+1$. For an ordered cross-dependent trace collection $D$, the adjusted size in role $i$ is

\[
P_{D,i}(t)=\sum_{x\in D_i}t^{|\{j:x_j=s\}|}-(i-1)(t+s-1)^{k-1}.
\]

The exact strict cutoff is $\max_D\min_i P_{D,i}(t)$. Every ambient obstruction is dominated by one of the pullbacks and every pullback in the maximum is itself an obstruction. The maximum is nonnegative since all colors may use the same first $s-1$ layers of one coordinate. An integer offset $c$ fails the strict test precisely when there is a collection with adjusted minimum at least $c+1$.

Each $P_{D,i}$ has coefficient absolute sum at most $2s^k$. The trace contributes at most $s^k$, and the offset contributes at most $(s-1)s^{k-1}$. Thus every difference has absolute sum at most $4s^k$. For a nonzero difference of degree $d\ge1$, the leading nonzero integer coefficient contributes absolute value at least $t^d$, whereas the lower terms have total absolute value at most $4s^k t^{d-1}$ for $t\ge1$. Every pairwise comparison therefore stabilizes for $t>4s^k$. It follows that $c(n,s,k)$ is one integer polynomial for all $n\ge 4s^k+s$. The eventual polynomial is obtainable by ordering the finite adjusted polynomials lexicographically from the coefficient of highest degree to the constant term, taking the minimum for each trace collection, then the maximum.

## A stronger general lower bound from the same obstruction

Distribute $s$ distinguished vertices among the $k$ parts with counts $d_1,\ldots,d_k$. Take the first family to consist of edges meeting at least two distinguished vertices and every other family to consist of edges meeting at least one. A rainbow would use at least $s+1$ distinct distinguished vertices. This is the two-hit/one-hit construction of Kupavskii and Popova, with the distinguished vertices distributed across more parts. [Kupavskii–Popova, Claim 7](https://arxiv.org/html/2502.03105v2#S2)

Write $E_2=\sum_{i<j}d_i d_j$. A union bound gives first-family size at most $E_2n^{k-2}$. The second Bonferroni inequality gives each other family size at least $sn^{k-1}-E_2n^{k-2}$. For $n\ge\max(s,2E_2)$, their adjusted sizes are therefore at least $E_2n^{k-2}$. The first family determines the obstruction's minimum adjusted size. Its exact size polynomial, by inclusion-exclusion for at least two hits, is

\[
\sum_{j=2}^k(-1)^j(j-1)e_j(d_1,\ldots,d_k)n^{k-j}.
\]

An edge hitting $r$ distinguished vertices has weight $\sum_{j=2}^r(-1)^j(j-1)\binom rj=1$ for $r\ge2$, by the binomial identity and its first derivative, and zero for $r\le1$. Balancing the $d_i$ maximizes $E_2=(s^2-\sum_i d_i^2)/2$. This gives a leading lower coefficient at least $E_2$, strictly above $\lfloor s^2/4\rfloor$ from the two-part allocation when $s,k\ge3$. For three colors and three parts this gives $3n-2$ starting at $n=6$. Together with the published sufficient bound for fixed $s,k$, the eventual polynomial has degree exactly $k-2$.

The polynomial stabilization bound and the balanced obstruction are direct consequences of the cited methods. Wider priority for either consequence has not been established. The sharp equality for $(s,k)=(3,3)$ uses the separate exact trace comparison.
