# Cancellation bounds for comparative probability orders

**Jaewoo Lee** · Research note · Version 0.1.0 · 29 December 2026 (KST)

**Result.** For all $n\ge 7$, the class admitting weak probability scores has threshold $g(n)=n$. In the unrestricted class $f(7)=7$ but $f(9)=10$. Thus the joint conjecture fails, even though the assertion about $g$ holds. The nine-atom example and its verification are independent of the much larger computation for seven atoms. The same matrix test gives $f(n)=n+1$ for $9\le n\le 27$. The present arguments leave $f(8)$ and the values for $n\ge 28$ at either $n$ or $n+1$.

## Definitions

Let $A\succ B$ be a strict total order of the subsets of an $n$-element set with the empty set least. Adding a common event disjoint from both sides preserves and reflects each comparison. The comparison therefore depends only on the direction $u=1_A-1_B$. Every nonzero ternary vector is such a difference. Write $P$ for the chosen directions, one per opposite pair.

A cancellation of width $m$ uses $m$ distinct strict ordered pairs with positive integer coefficients such that the corresponding weighted sum of directions is zero. The condition $C_m$ excludes such a cancellation. In a minimum-width cancellation, equal directions can be merged because their coefficients add. Width measures the number of distinct comparisons. Multiplicities can be much larger.

The threshold $f(n)$ is the least $k$ for which $C_4,\ldots,C_k$ imply strict representation by additive probability. For $g(n)$ we restrict to orders admitting a nonzero nonnegative score vector $p$ with $p\cdot u\ge 0$ for all $u\in P$. Ties in the scores are allowed.

The [Lean definitions](lean/Defs.lean) use integer scores. Dividing by the sum gives probabilities. Conversely, the weak conditions with sum one define a bounded rational polytope, which has a rational vertex whenever nonempty. For a strict representation all singleton weights are positive, so sufficiently close rational approximations preserve the finitely many strict inequalities. Clear denominators in either case. This passage from real to rational scores is a mathematical argument outside the integer formalization.

These are the width conventions of [Conder and Slinko (2004)](https://doi.org/10.1016/j.jmp.2004.08.004), including [Conjecture 21 in the author version](https://www.math.auckland.ac.nz/~slinko/Research/Conder-Slinko2.pdf#page=14). Related work includes [Slinko, Theorem 8 and Problem 4](https://www.math.auckland.ac.nz/~slinko/Research/survey5.pdf#page=17) on small dimensions and the general questions, [Marshall (2007)](https://doi.org/10.1016/j.jmp.2007.05.003) on a family of primes and [He, manuscript WRS-P008467-v1](https://worldresearchstate.com/research/papers/WRS-P008467/v/1/) on $g(14)$.

## Two general upper bounds

Strict representation fails exactly when zero lies in the convex hull of $P$, by strict separation and the presence of the positive unit vectors. A minimal convex representation of zero uses affinely independent directions and has rational coefficients. Clearing denominators gives a cancellation of width at most $n+1$. In the weak class all participating directions lie in the hyperplane perpendicular to $p$, reducing the bound to $n$.

Widths one and two are excluded by strictness and orientation. For width three suppose $a u+b v+c w=0$ with positive coefficients and $c$ largest. If $u,v$ have no common nonzero entry of the same sign, then $u+v=-w$. Indeed, at a nonzero coordinate of $w$ exactly one of $u,v$ can contribute, since opposing signs cannot attain magnitude $c$. Elsewhere $u,v$ cancel. If instead $u,v$ agree at some nonzero entry, then $c=a+b$. Both equal $-w$ on the support of $w$. Off that support $u,v$ are opposite or both zero. Thus $u+w$ and $v+w$ are opposite ternary vectors, nonzero since $u=-w$ is impossible. Both cases contradict closure of positive directions under ternary sums. This closure follows by realizing the summands as consecutive event differences coordinate by coordinate and applying transitivity. See [the formal upper bounds](lean/Upper.lean).

## The nine-atom counterexample

Take an invertible ternary matrix $X$ with rows $x_i$. Set $d=|\det X|$ and $M=dX^{-1}$. The certificate requires every entry of $M$ to be positive and the following finite test to hold. For each nonzero ternary row $u$ other than $\pm x_i$, the entries of $uM$ are either all strictly positive or all strictly negative.

Choose $u$ precisely when $uM$ is strictly positive in every coordinate, together with the exceptional directions $-x_i$. Their images are $-d e_i$. Exactly one orientation of each pair is selected, and positivity of $M$ puts each $e_j$ in the selection. A positive combination summing to zero must contain at least one strictly positive image and all $n$ negative axes. Thus it uses at least $n+1$ directions. In particular, a three-comparison cycle is impossible, proving transitivity of the induced total comparison. The common-event axiom holds by construction.

The first row of $MX=dI$ supplies a cancellation

$$
d e_1+\sum_{i=1}^{n} M_{1i}(-x_i)=0.
$$

At $n=9$, $d=1$ and the coefficients following the first are $390,430,548,340,565,758,826,421,1140$. This obstruction has width **10** and total multiplicity **5,419**. Only the width is proved minimal. A weak score must tie every comparison in the relation and hence be orthogonal to every row of the invertible $X$. This rules out any nonzero weak score.

[The example](expected/order9.log) exhibits the events and ranks. [The Lean theorem](lean/CheckNine.lean) checks the order, absence of smaller cancellations, existence at width ten and failure of weak representation.

### How the larger matrices are checked

For each [matrix](data/f_certificates.json), [rational elimination](checks/inverse.py) verifies the two inverse identities and positivity. The [integer sweep](checks/sweep.cpp) writes each ternary $u=a-b$ uniquely on disjoint coordinate blocks. Order the partial vectors by $s(v)=\sum_j(vM)_j$. Equal scores across the two lists occur only at the zero pair. For $s(a)>s(b)$ the coordinate maxima over the eligible prefix of $b$ check $(aM)_j\ge(bM)_j$ simultaneously for every such pair. Count all equalities with multiplicity. Exactly $n(n-1)$ zero coordinates occur, all already accounted for by $XM=dI$. Sign reversal handles the other half. For dimensions 15 through 27 this exact finite check is outside Lean.

## Why the weak threshold is sharp in every dimension

Construct a positive score $p$ with exactly $n$ opposite pairs of nonzero ternary ties. Require the representatives to have rank $n-1$ with a unique relation up to scale using every row. Orient the ties to make the coefficients positive. Rank events by score and use these orientations for ties. A directed triangle would consist of three ties and contradict minimal support. Every cancellation is on ties, so its width is at least $n$, and the relation realizes that width.

[Direct constructions](lean/Direct.lean) cover 7 through 11. For larger $n$, write $n=t+4k+5$ with $7\le t\le10$ and $k\ge0$. Starting with a [seed](lean/Tops.lean) $(q,d)$, track ternary rows satisfying $q\cdot w=du$ with integer $|u|\le5$. In dimension $r$ there are $r+1$ nonzero pairs, all with $|u|=4$ or $5$, of rank $r$. A full-support relation has signed coefficient totals $5,-4$ for the two carry magnitudes, after a possible global sign change. For each magnitude count positive carries with sign $+1$ and negative ones with sign $-1$.

Repeat $(q,d)\mapsto ((4d,8d,16d,32d,19q),7d)$ exactly $k$ times. The carry equation is $7u=19u'+4(x_1+2x_2+4x_3+8x_4)$. Coprimality of $d$ with 114 ensures the old carry is integral and the size bound gives $|u'|\le5$. Each nonzero old carry extends uniquely. The zero carry introduces four independent new row pairs with relation coefficients $(2,1,1,2)$ in the order used by the [block checks](checks/blocks.py). The two signed totals are unchanged. Projection to the old coordinates and independence of the four new rows give uniqueness of the extended relation.

Finally set $p=(2d,5d,6d,8d,9d,6q)$. The equation for a tie becomes $6u'=-(2x_1+5x_2+6x_3+8x_4+9x_5)$. Again each old row extends uniquely, and four new independent pairs enter with coefficients $(1,1,1,1)$. The final count is $t+1+4k+4=n$ with rank $n-1$. The finite local checks and the induction are supplied in [Block](lean/Block.lean), [Main](lean/Main.lean) and [Final](lean/Final.lean).

## Seven atoms

The seven-atom lower example is due to Conder and Slinko. A separate exhaustive upper-bound certificate excludes a nonrepresentable order passing through width seven. The [seven-atom guide](seven/README.md) describes how to generate and check the tree. Its independent traversal counts 6,102,911 leaves. The [final theorem](seven/src/Paper.lean) depends on checking the tree in Lean. A quick traversal alone does not establish the theorem.

## Verification scope

The [reproduction guide](README.md) separates the formal statements, finite tests and seven-atom build. Claude and ChatGPT/Codex assisted with mathematical development, formalization, checking and drafting. No claim of peer review or chronological priority is made here.

[Verification files and citation information](https://github.com/jaewoolee013/comparative-probability-cancellation)
