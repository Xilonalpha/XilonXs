---
abstract: |
  We study the optimal right-list completions of two noncanonical
  two-center families associated with finite deficit-two choice-number
  thresholds. For each family, a discrete saturation argument reduces
  the completion orbits to coordinate-line partition orbits of a
  $(s-1)$-dimensional grid of alphabet size $s-2$. At $s=6$, we compute
  exactly the orbit strata using at most four directions. The total with
  five active directions is not evaluated here. We give source,
  fixed-term counts, and a Lean audit of the dual equality steps used in
  the reduction, distinct from the numerical enumeration.
author:
- XILONAI Research Project
date: 12 December 2026 --- working draft
title: |
  Optimal completions of the two exceptional deficit-two families:\
  line partitions and exact orbit counts
---

# The covering problem and the two families

Let $s\ge6$, $p=s-1$ and $q=s-2$. The base consists of $s$ pairwise
disjoint $s$-lists $B_j$ and two disjoint $s$-lists $A,D$. Ordinary
blocks meet both centers in exactly one color each. At a distinguished
block $i$, either $A$ alone misses the block (the pendant case) or both
centers miss it (the isolated case). A missing incidence is supplied by
a new exterior color; write $a$ for the exterior color of $A$, $d$ for
that of $D$ in the isolated case, and $d_0$ for the marker of $D$ in
$B_i$ in the pendant case. A completion is a family of $s$-subsets such
that every minimal hitting set of the base contains one of them. The
threshold in these cases is
$$U_2(s)=s^s-2(s-1)^s+(s-2)^s+s(s-2)^{s-2}.$$ Allagan et al. [@allagan]
provide the covering framework, canonical two-center construction, and
coordinate-line analysis for that canonical family. The finite threshold
and dual certificates used here belong to the separate XILONAI proof
development [@xilon].

# Dual equality and the free lines

For each minimal target $T$ assign its certified nonnegative weight
$w(T)$. Each completion member $R$ has load
$\sum_{T\supseteq R}w(T)\le1$, and the weights sum to $U_2(s)$. Summing
incidences in both orders shows that a completion of size $U_2(s)$ has
unit load at every member and covers each positive-weight target exactly
once. Zero-weight targets remain subject to the primal covering
requirement. In the pendant case the forced, doubled, normal, and
special classes have respective weights $1,1/p,1/p,1/q$. Targets with
$a,d_0$ and an ordinary $D$ marker have weight zero. In the isolated
case the weights are $1,1/s,1/s,1/(sq)$ for forced, doubled,
one-exterior, and two-exterior targets.

::: proposition
**Proposition 1**. *For either exceptional base, the free choices in an
optimal completion are precisely line partitions of the neutral product
on the $s-1$ ordinary blocks. Isomorphism of completions is equivalent
to equality of their partition orbits under
$S_q^{\,s-1}\rtimes S_{s-1}$.*
:::

::: proof
*Proof.* Here a doubled target has both center markers in the same
ordinary block and one neutral entry in every other block. A right list
with no exterior that meets every block is a transversal. If it hits
both centers it is forced. If it hits exactly one, it has at most two
minimal extensions: the other center's sole exterior, or a marker in the
block providing the unique hit of the first center. Each such extension
weighs at most $1/q$. If it hits neither, only the pair of exteriors can
give a minimal extension. Thus no such nonforced transversal is tight.
Without exteriors and with a missed block, only doubled targets are
available. Tightness requires omitting the distinguished block, whose
neutral palette attains the dual quota $p$ or $s$. These doubled right
lists are consequently forced.

In the isolated case, one exterior and a hit of the other center allows
at most the $s$ choices in the omitted block; equality requires omitting
$i$. Missing the other center gives at most one one-exterior extension
and at most $s$ two-exterior extensions, of load at most $1/s+1/q<1$.
With two exteriors the member omits two blocks. The quota $sq$ is
reachable only if one is $i$, since ordinary neutral palettes have size
$q$. The remaining direction is an ordinary coordinate line. The
exact-once condition partitions the ordinary neutral product; the color
in $B_i$ is immaterial.

In the pendant case tight members with $a$ are either normal or special.
A normal line omits one block and has a fixed ordinary $D$ marker.
Suppose such a line varies an ordinary direction $j$. Choosing its $D$
marker gives a point with two ordinary $D$ markers. Replacing the entry
in $B_i$ by $d_0$ creates a zero-weight target. It cannot be covered by
a special member (one deletion cannot remove both ordinary markers), nor
by deleting $a$ (a subunit interior transversal). Deleting $d_0$
therefore forces the normal line varying $i$. This overlaps the alleged
normal line on the original positive target. Thus all normal lines vary
$i$, and they also cover the zero-weight targets. Special lines, with
markers $a,d_0$, freely partition the ordinary neutral product.

In either case any such partition gives a cover of the requisite size:
every special line represents one right list, and every other class is
unchanged. The exceptional block and the special marker pair are
intrinsic. An isomorphism therefore permutes the ordinary blocks and
their neutral palettes. Conversely those permutations lift to a
relabeling of colors preserving the forced parts and transporting the
special lines. ◻
:::

# Counting fixed partitions and direction strata

Let $G=S_q^n\rtimes S_n$ on $[q]^n$, $n=s-1$. For $g\in G$, let $P$ run
over its point orbits and $O$ over its line orbits. Write $c_{OP}$ for
the number of lines of $O$ through a particular point of $P$. It is
constant along $P$. Consequently
$$\operatorname{Fix}(g)=[\prod_P z_P]\prod_O
 (1+\prod_P z_P^{c_{OP}}).$$ This is an exact-cover calculation on orbit
incidence, and discards line orbits with internal overlap. Averaging
$\operatorname{Fix}(g)$ with conjugacy-class weights gives the number of
isomorphism classes. For $q=4,n=5$ there are 506 conjugacy classes,
obtained by attaching one of the five palette cycle types to each axis
cycle.

To count partitions using exactly $k$ directions, designate the set of
$k$ active axes and use $W_k\times W_{n-k}$, where
$W_j=S_q^j\rtimes S_j$. If the internal axis permutation is $\sigma$,
the used subset is a union of its cycles. Apply inclusion--exclusion
over these cycles. On a retained union $J$, directions outside $J$ are
forbidden. The passive-coordinate permutation includes both the
originally passive axes and the axes removed by inclusion--exclusion.
For each passive point orbit of length $r$, the initial local partition
must be fixed by the $r$th power of the restricted internal element. Its
choices multiply over passive orbits. This proves the claimed finite
formula without enumerating all labeled five-dimensional partitions.

::: center
  Active directions     Classes for either family, $s=6$
  ------------------- ----------------------------------
  1                                                    1
  2                                  111,232,040,422,717
  3                            6,506,986,496,246,595,267
  4                        3,251,630,825,488,724,381,146
  At most four             3,258,137,923,217,011,399,131
:::

For exactly four directions, the weighted numerator is
$621396327604231883680758890496$ and the group order is $191102976$. The
190 local four-dimensional fixed counts, including the identity, were
cross-checked by separate Python and C++ computations. The outer
inclusion--exclusion was evaluated both over internal axis cycles and
over all axis subsets reduced to their invariant core. The
four-dimensional total is 851 isomorphism classes. Schaefer [@schaefer]
previously tabulated the emphlabeled four-dimensional count
$25{,}485{,}872$; we reproduce it.

# The remaining identity and the audit boundary

Let $t(S)$ count line partitions of a subset $S\subseteq[4]^4$ by lines
wholly within it. Slice along one axis of $[4]^5$. The complement of $S$
specifies the transverse lines, and the same $S$ is partitioned
independently in each of the four slices. Thus the labeled identity term
is $\sum_{S\subseteq[4]^4}t(S)^4$. One can further group $S$ by $W_4$
orbits. Already the packings in one fixed direction of $[4]^4$ give
$2^{64}$ distinct domains, so the direct moment computation is not a
feasible final method. With a fixed axis in a general group element, the
same reduction uses invariant domains and fixed tilings for powers of
the restricted permutation on each slice cycle.

The accompanying ledger records the resolved terms and leaves unresolved
terms unset, not zero. The bounded five-dimensional ledger resolves 256
of 506 terms; 168 of these agree between two DP implementations. Their
contribution alone certifies at least 2,995,092 classes with all five
directions, by nonnegativity in Burnside's average. The full
five-direction count is not claimed here. The exact-once lemma, its two
concrete dual instantiations, the tight exterior split for the pendant
case, and the two-exterior omission lemma for the isolated case are
checked in Lean without added native computations. The complete
geometric classification above remains a mathematical proof, not an
end-to-end Lean theorem in this release.

::: thebibliography
9 J. Allagan et al., *Beyond the First Two Choice-Number Thresholds of
Complete Bipartite Graphs*,
[arXiv:2612.00371](https://arxiv.org/abs/2612.00371), 2026, especially
Theorem 3.2 and Corollary 7.14. Z. Calin, XILONAI preprint on Conjecture
8.1, [Zenodo 25126731](https://doi.org/10.5281/zenodo.25126731), 2026,
and the subsequent project proof supplements. A. Schaefer,
*Endomorphisms of the Hamming Graph and Related Graphs*,
[arXiv:1602.02186](https://arxiv.org/abs/1602.02186), 2016, Table 1 and
Remark 4.5. N. D. Ahmed and R. Kunjwal, *Characterizing unitaries via
quasi-process functions*,
[arXiv:2610.00579](https://arxiv.org/abs/2610.00579), 2026, §V.2. J.
Erde, *Matchings in the hypercube with specified edges*,
[arXiv:2404.03950](https://arxiv.org/abs/2404.03950).
:::
