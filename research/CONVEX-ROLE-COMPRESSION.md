# Convex role compression of bounded Rado rows

2026-12-07. AI-assisted paper proof; mathematical priority and independent
review not established. This attacks the infinite bounded-remainder gap
in PR #33, not the original partition relation directly. No new forcing
preservation result is asserted.

Write λ=ℵω, κ=λ⁺. Assume 2^ℵ₀<κ and the following positive caliber:

(C) Every κ-indexed family of countable partial binary functions on a
set of size ≤λ has a κ-indexed subfamily with a common total extension.

This is the negation of the signed witness W(λ) in SIGNED-SEPARATION.md
(with the indexed version equivalent by regularity). In the non-strong-
limit small-continuum residual regime, (C) follows from the universal
extension construction in CALIBER-AND-COHEN-PRESERVATION.md / PR #14.
No forcing is needed in the proof below. The assumption is essential
to the present argument; do not claim it in the strong-limit case.

## 1. Arbitrary ordinal alphabets compress to initial cardinals

For each n let L_n be an ordinal of cardinality ≤λ (nonempty), and
let r_α(n)=(a_α(n),b_α(n),c_α(n)) be triples in L_n, α<κ.
Use the repo's Rado adjacency p→q iff
p₀<q₀ and p₁<q₀<p₂<q₁, symmetrized.

**Compression theorem.** There are a κ-sized set A of row indices and
rows s_α(n) on the initial ordinal
ν_n=max(ℵ₀,|L_n|) such that, for α,β∈A and each n,

    Adjacent(r_α(n),r_β(n)) ⇒ Adjacent(s_α(n),s_β(n)).

In particular a full-sized independent set for the compressed rows
pulls back to one for the original rows. The implication is in this
direction only; the compression may introduce edges.

### Convex decomposition

For each L_n choose a rooted tree of nonempty convex intervals.
The root is L_n. An interval of ordinal type γ>1 is split into proper
convex subintervals with strictly smaller order types, in their natural
order, indexed by an initial ordinal of cardinality ≤|L_n|.

For a successor γ=δ+1>1 take the prefix of type δ and the final
singleton. For limit γ choose a continuous strictly increasing
cofinal sequence in γ of length cf γ starting at 0; use the successive
half-open intervals. Each has type at most its upper endpoint <γ.
Singletons are leaves. Each individual branch terminates after
finitely many steps: otherwise the interval order types along it
would form a strictly decreasing infinite sequence of ordinals.
No uniform bound on the finite depths is assumed.

At each depth the intervals are pairwise disjoint. The tree has at
most max(ℵ₀,|L_n|) nodes (inject each level into L_n using least
elements). Over all n, the set of identifiers (n,node,child index)
has cardinality ≤λ.

For an increasing triple a<b<c, there is a first node at which its
three entries occupy more than one child. Record its depth d and
its ordered split type:

    AB|C, A|BC, or A|B|C.

For a non-increasing triple instead record one of the two types
a≥b or b≥c (choose a≥b in the overlap). Both classes are independent:
in the first no incoming directed edge is possible between members,
in the second no outgoing directed edge is possible. This follows
directly from the strict inequalities in Forward.

Thin the κ rows to a common sequence of depth/type records, including
the non-increasing types. There are at most ℵ₀^ℵ₀=2^ℵ₀<κ such
sequences, so regularity suffices. The splitting node itself is NOT
required to be common, which could cost κ possibilities.

### Signed role separation

For every remaining row and coordinate with an increasing triple,
assign role 0, 1, or 2 to each of the distinct occupied children at
its first splitting node, in their left-to-right order. These are
partial functions on the identifiers (n,node,child index), with at
most three entries per coordinate. They are countable and consistent
within each row. Encode each role by two bits on disjoint copies of
the identifier set. Assumption (C) thins to κ rows agreeing on the
role of any common identifier. Thus distinct roles never occupy the
same child at the same splitting node across two retained rows.

### Edge calculation

Fix n. If the common type is non-increasing, replace every triple
by the constant (0,0,0); no original edge is lost.

Otherwise consider a directed original edge p→q. At their common
recorded depth, their splitting nodes must coincide. If they differed,
their enclosing intervals would be disjoint and convex. The inequality
p₀<q₀ puts p's interval strictly before q's, contradicting q₀<p₂.
We may therefore compare child indices using one monotone quotient map.

* AB|C: q₀<p₂<q₁ implies that p₂ lies in the child containing
  both q₀ and q₁. But p₂ has role 1 and q₀,q₁ role 0, contradiction.
* A|BC: p₁<q₀<p₂ implies that q₀ lies in the child containing
  both p₁ and p₂. But q₀ has role 0 and p₁,p₂ role 1, contradiction.
* A|B|C: the inequalities p₁<q₀<p₂<q₁ give weak inequalities
  between the child indices by convexity. Each compares different
  roles, so each is strict. The child of p₀ lies strictly before
  the child of p₁, hence before the child of q₀. The quotient
  triples therefore satisfy the original strict Rado Forward
  relation.

The same argument with p,q exchanged handles the reverse orientation.
On the A|B|C coordinates take s_α(n) to be the three child indices,
as elements of ν_n; on the remaining coordinates take (0,0,0).
The edge implication follows. QED.

This argument is not an order embedding of an arbitrary ordinal into
its cardinal (which generally does not exist). The convex hierarchy and
signed role agreement are both needed. The construction allows different
nodes on different rows and arbitrary finite depths across coordinates.

## 2. Application to the actual bounded remainder of PR #33

Suppose θ_n are finite uncountable successor alephs, with a row family
on θ_n³. The scale split in PR #33 produces a κ-sized family and
an infinite or finite remainder K on which all three entries are
eventually ≤h(n)<θ_n. In the non-strong-limit test regime (C) holds.
Thin to a common finite exception cutoff; at those finitely many
coordinates thin to identical triples. Apply the theorem on K above
the cutoff with L_n=h(n)+1. The resulting alphabet is

    ν_n=max(ℵ₀,|h(n)+1|)<θ_n.

Thus the arbitrary bounded ordinal types can be replaced by strictly
smaller initial cardinals, while retaining a full-sized row family
and preserving every potential original adjacency on the remainder.
This resolves the ordinal-compression step, not the cardinal-descent
step. No bound on the supremum of ν_n is assumed.

The other regions of the split are unaffected by the thinning:
the robust tail-cofinality property of PR #33 survives arbitrary
κ-sized thinning, and the fixed cuts remain independent. Therefore
if the compressed remainder is made independent, the previously
described fresh-column capture on the first cofinal region and the
fixed cut arguments eliminate the whole original row family. In a
forcing application the thinnings/compression should be made in the
intermediate model containing the rows, before the final fresh-column
capture; ensure (C) there, not merely in a later extension. In the
constant large Cohen-product model this can be arranged by retaining
enough columns at the first uncountable level in the intermediate
model to witness the required large power, subject to the previously
stated cardinal-preservation and support hypotheses. This is a
conditional combination, not a new forcing theorem.

In particular, when the compressed remainder is uniformly small
(ν_n bounded below λ) it is handled by a common palette signature,
as in PR #33; when it lies on regular products with an available
scale and robust third-coordinate cofinality, the prior destruction
theorem can be applied again, using distinct unused columns if
several coordinates share a cardinal. The latter application needs
the exact product-scale and forcing hypotheses of PR #33.

## 3. Remaining high-value gap

For arbitrary rows one cannot yet conclude that finitely many
descents suffice. A sequence of finite cardinal ranks can remain
unbounded after every fixed number of strict coordinatewise decreases.
Nor does countably many κ-sized thinnings guarantee a κ-sized
intersection. A complete argument must obtain compatible role
assignments and scale/cut choices for a whole adaptive descent in
one thinning, or find a direct independent box that handles the
unbounded rank profile. The lemma removes the obstruction that
bounded ordinals may have order type larger than their cardinal,
but does not solve that simultaneous-descent problem.

Next precise target: design a preassigned forest of convex partitions
and cardinal-rank profiles, then use a single countable-support
caliber thinning for all role choices, together with a uniform
scale-splitting argument that does not intersect countably many large
sets. Check compatibility with the fresh-column density argument.
Failure of (C) in other regimes and all non-Rado witnesses must
remain separate from this approach.

Sources within this repository: PR #14 (caliber obstruction), PR #31
(fresh-column capture), PR #33 (robust three-projection split),
RadoReduction.lean (local adjacency and triangle-freeness). No
external search, priority claim, Palomar submission, or claim of
a ZFC solution. The local quotient inequalities are proposed for
Lean replay separately from the cardinal/ordinal theorem.
