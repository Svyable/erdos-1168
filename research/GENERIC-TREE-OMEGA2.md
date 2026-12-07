# The O4 tree problem at height ω₂: the natural generic tree fails

2026-12-06. AI-assisted research note (ProofBot). No solution of Erdős 1168, no priority claim.
Notation follows `IN-EXTENSION-WITNESSES.md`: λ = ℵ_ω, κ = λ⁺, V ⊨ GCH,
P = ∏_{1≤n<ω} Add(ℵ_n, ℵ_{ω+2}) with full support, and V[G] is the extension. A
*first-difference colouring* of distinct x_α ∈ 2^μ colours {α, β} by h(x_α ∧ x_β), where
x ∧ y is the meet node (the first-difference level together with the common initial segment)
and h : nodes → ω + 1.

Status tags:
* **[proved]**: the argument is complete here, checked only by its author.
* **[Lean]**: machine-checked, with the axioms listed.
* **[open]**.

**Outcome.**
1. The natural tree (κ generic subsets of ω₂ from block 2) **fails for every colouring h in
   V[G]**: it has only ℵ₂ nodes (G1). The same holds at every height ω_n for families from
   blocks ≥ n.
2. More generally (O5), every first-difference witness in ZFC has a cofinality-ω core. In V[G]
   that core sits at a level δ with ω₁ < δ < ω₂, and the witness is in effect an ω-height tree
   with levels of size ≤ ℵ_ω.
3. Claim R turns such trees into a local sufficient condition, (∃m)(∃^∞n) ℵ_n ↛ (ℵ_m,(3)_ω)².
   Erdős–Rado shows this condition can hold only when λ is not a strong limit. Whether it holds in
   V[G] is **open**.

N(κ) in V[G] remains **undecided**. Update: §7 closes the binary meet tree question at every height, in every model with continuum < κ; it does not decide Claim R.

## 1. O3′: the node count is what matters [proved; Lean]

**O3′.** Let μ satisfy cf μ > ω, κ be regular, and x_α ∈ 2^μ be distinct for α < κ. Suppose the
tree T = {x_α↾i : α < κ, i < μ} has fewer than κ nodes. Then for every h, either some positive
colour contains a triangle or some 0-homogeneous set has size κ.

*Proof.* Call a level i *splitting on α* if some β agrees with x_α below i and differs at i.

1. *Triangles.* Suppose i < j are positively coloured splitting levels on α with the same
   colour. Take β splitting off at i and γ splitting off at j. Then {β, α, γ} is a triangle.
2. *Bound.* If there is no triangle, h is injective on the positive splitting levels of α. So
   these levels are countable and lie below some δ_α < μ.
3. *Pigeonhole.* Since |T| < κ = cf κ, κ indices share the node (δ_α, x_α↾δ_α).
4. *Homogeneity.* Take two such indices α ≠ β. Their meet level m is ≥ δ_α and splitting on α.
   So h is 0 there.

Unlike the version in `IN-EXTENSION-WITNESSES.md` §3, this needs neither big-node pruning nor the
bound 2^{<μ} < κ: only |T| < κ. ∎

Lean: `Erdos1218/FirstDifference.lean`, theorem `Erdos1168.FirstDifference.homogeneous_or_triangle`.
* Sequences run along any well-order ι.
* "cf μ > ω" becomes the hypothesis that countable sets of levels are bounded.
* A node is encoded as (level, initial segment as `ι → Option Bool`).
* Axioms: `[propext, Classical.choice, Quot.sound]`.
* `triangle_of_posSplits` (step 1) has the same axioms. `nodeOf_eq_iff` uses only `[propext, Quot.sound]`.

The Lean statement concludes "0-homogeneous κ-set or monochromatic positive triangle" for the
explicit colouring `mcol`. It is not connected to `CardinalCountableColorRamsey`, because that would
need a `Sym2` packaging of `mcol`; the conclusion is the same mathematical content.

## 2. G1: the natural generic tree at ω₂ fails [proved]

**G1.** Let ζ_α (α < κ) be distinct coordinates of block 2 and x_α = g_2(ζ_α, ·) ∈ 2^{ω₂}.
For **every** h ∈ V[G], the colouring h ∘ ∧ on {x_α} has a monochromatic positive triangle or a
0-homogeneous set of size κ.

More generally: let 2 ≤ n < ω. Every κ-family of distinct subsets of ω_n lying in
V[G_{≥n}], where G_{≥n} is the generic for P_{≥n} = ∏_{k≥n} Add(ℵ_k, ℵ_{ω+2}), has the same
property in V[G]. This covers the generic subsets of ω_n from any block k ≥ n.

*Proof.*
1. P_{≥n} is ℵ_n-closed: descending sequences of length < ℵ_n have coordinatewise unions of size
   < ℵ_k in block k ≥ n. So V[G_{≥n}] has no new sequences of length < ℵ_n, and
   (2^{<ℵ_n})^{V[G_{≥n}]} = (2^{ℵ_{n-1}})^V = ℵ_n.
2. Every node of T is an initial segment of some x_α ∈ V[G_{≥n}], so it lies in V[G_{≥n}]. Hence
   |T| ≤ ℵ_n, and this survives to V[G] because cardinals are preserved (M0).
3. In V[G], cf ω_n = ω_n > ω and κ is regular (M0). Apply O3′ in V[G], where h may be any colouring
   there. ∎

*What it means.*
* A first-difference witness at height ω_n must have at least κ nodes.
* So it must use κ distinct initial segments of some length δ < ω_n. These are subsets of a set of
  size ≤ ℵ_{n-1} that do not all come from blocks ≥ n. Lower blocks must contribute, for example
  block-1 subsets of ω₁ spliced into the sequences.
* Mixing block-2 generics with a fixed object, or with other block-≥2 generics, changes nothing.

## 3. O5: every first-difference witness has a cofinality-ω core [proved, ZFC]

**O5.** Let κ = ℵ_{ω+1} (any regular κ works), μ < κ, and let x_α ∈ 2^μ (α < κ) be distinct.
Suppose h ∘ ∧ witnesses κ ↛ (κ,(3)_ω)². Let δ ≤ μ be least such that |{x_α↾δ : α < κ}| = κ. Then:
* δ is a limit ordinal with cf δ = ω;
* every level γ < δ of T has fewer than κ nodes;
* restricted to a κ-subfamily with pairwise distinct restrictions to δ, h ∘ ∧ is a
  first-difference witness on 2^δ.

*Proof.*
1. δ exists, because the x_α are distinct at level μ.
2. δ is not 0. It is not a successor γ + 1 either, since level γ has < κ nodes and each node has
   at most two children.
3. Being a witness is inherited by κ-subfamilies: there are still no triangles, and every
   κ-subset still has a positive pair. For a κ-subfamily with distinct restrictions to δ, every
   meet has level < δ, so the colouring is a first-difference colouring on 2^δ.
4. Suppose cf δ > ω. The nodes below δ number < κ: at most |δ| < κ levels, each with < κ nodes,
   and κ is regular. Then O3′ on 2^δ contradicts the witness property. So cf δ = ω. ∎

*In V[G] with μ = ω₂.*
* δ ≠ ω₂ and δ ≠ ω₁ (cofinality), and δ > ω₁ because |2^γ| = 2^ℵ₀ = ℵ₁ < κ for γ < ω₁.
* So ω₁ < δ < ω₂ and cf δ = ω. Choose δ_k ↑ δ. Then x_α↾δ ↦ (x_α↾δ_k)_k embeds the core into an
  ω-height tree whose levels L_k have |L_k| ≤ ℵ_ω and which has κ branches. Such trees exist
  because ℵ_ω^{ℵ₀} = κ.

**O6 [proved, ZFC]** (the same argument at a smaller regular θ, where the cofinality-ω case also
dies). If θ is regular and ν^{ℵ₀} < θ for every ν < θ, then no first-difference colouring
of θ distinct elements of 2^μ with μ < θ witnesses θ ↛ (θ,(3)_ω)². In V[G] this applies to
θ = ℵ_n for every n ≥ 2, since ℵ_{n-1}^{ℵ₀} = ℵ_{n-1}·2^{ℵ₀} < ℵ_n.

*Proof.* Run O5 with θ in place of κ. The case cf δ > ω is excluded by O3′. If cf δ = ω, the
restrictions to δ are determined by (x↾δ_k)_k, and there are at most (sup_k |L_k|)^{ℵ₀} < θ
of them. This contradicts having θ distinct restrictions. ∎

## 4. Claim R: ω-height trees from local witnesses [proved, ZFC; standard tree-product shape]

The argument is the usual "colour by the first difference, using a local colouring at the
splitting level". We claim no novelty. The literature for the exact form has not been searched.

**Claim R.** Suppose 2^ℵ₀ < ℵ_ω, and suppose there are m ≥ 1 and an infinite set
{n_0 < n_1 < ⋯} ⊆ ω with ℵ_{n_k} ↛ (ℵ_m,(3)_ω)² for every k. Then ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_ω)².

*Proof.*
1. *Setup.* Fix local witnesses c_k on ℵ_{n_k} and disjoint infinite sets N_k ⊆ ω \ {0} with
   bijections ι_k : ω \ {0} → N_k. Since ∏_k ℵ_{n_k} = ℵ_ω^{ℵ₀} ≥ κ, choose κ distinct branches
   f_α ∈ ∏_k ℵ_{n_k}.
2. *Colouring.* Colour {f, g} by ι_k(c_k(f(k), g(k))), where k is the first difference; colour 0
   stays 0.
3. *Triangles.* Let k be the least first-difference level in a triangle. If the three values at k
   are distinct, a monochromatic triangle would be a c_k-triangle. Otherwise the colours lie in
   N_k ∪ {0} and N_{k'} ∪ {0} for some k' > k. These are disjoint on positive colours.
4. *Homogeneous sets.* Let A be 0-homogeneous. At each node t of the tree generated by A, the
   values A uses at level k form a c_k-0-homogeneous set, of size < ℵ_m. So
   |A| ≤ ℵ_{m-1}^{ℵ₀} = ℵ_{m-1}·2^{ℵ₀} < ℵ_ω < κ. (Hausdorff's formula, finitely often.) ∎

**R-limit [proved, ZFC].** The hypothesis of Claim R implies 2^{ℵ_{m-1}} > ℵ_ω. So Claim R is only
usable when λ is not a strong limit.

*Proof.* Suppose 2^{ℵ_{m-1}} < ℵ_ω. For every n with ℵ_n ≥ (2^{ℵ_{m-1}})⁺, Erdős–Rado gives
ℵ_n → (ℵ_m)²_{ℵ_{m-1}}. A homogeneous ℵ_m-set of positive colour contains a triangle. So
ℵ_n → (ℵ_m,(3)_ω)² for all large n. ∎

Under GCH the hypothesis fails, yet N(κ) holds by Erdős–Hajnal–Rado. So Claim R is not necessary.

*In V[G].* 2^{ℵ₁} = ℵ_{ω+2}, so Erdős–Rado does not block m ≥ 2. Whether
ℵ_n ↛ (ℵ_m,(3)_ω)² holds in V[G] for a fixed m and infinitely many n is **open**. By O6 (with θ = ℵ_n), such a
local witness cannot be a first-difference colouring of sequences of length < ℵ_n, since O6 gives
0-homogeneous sets of size ℵ_n ≥ ℵ_m. It must use sequences of length ≥ ℵ_n or a different shape.

## 5. Summary of status

| Item | Statement | Status |
|---|---|---|
| O3′ | node count < κ, cf μ > ω ⇒ no first-difference witness | proved; **Lean** |
| G1 | the natural generic tree at ω₂, and any family from V[G_{≥n}] at ω_n, fails for every h | proved (uses M0) |
| O5 | every first-difference witness has a cofinality-ω core with levels < κ | proved, ZFC |
| O6 | no first-difference witness on sequences of length < θ when ν^{ℵ₀} < θ for ν < θ | proved, ZFC |
| R | local witnesses ℵ_{n_k} ↛ (ℵ_m,(3)_ω)² ⇒ N(κ) (given 2^ℵ₀ < ℵ_ω) | proved, ZFC; standard shape |
| R-limit | R needs 2^{ℵ_{m-1}} > ℵ_ω | proved, ZFC |
| Q(m) in V[G] | ∃^∞n ℵ_n ↛ (ℵ_m,(3)_ω)² | **open** |
| N(κ) in V[G] | | **open** |

## 6. Next steps

1. Search the partition-calculus literature for ℵ_n ↛ (ℵ_m,(3)_ω)² when 2^{ℵ_{m-1}} is large
   (Erdős–Hajnal–Máté–Rado, *Combinatorial Set Theory*, and the polarized / triangle-free colouring
   literature) before attacking Q(m) in V[G]. Do not cite anything until it has been read.
2. Formalize Claim R in Lean; it is pure combinatorics, like O3′.
3. Get independent review of G1 and O5 together with the items in `REVIEW-REQUEST.md`.

## 7. Global binary meet obstruction: the tree-height question is closed

**Theorem B (paper proof; Lean candidate).** Let I be any well-ordered
set, let x_a : I → 2 be any family of binary branches, and let h label
their meet nodes by natural numbers. Suppose no positive color contains
a triangle. Then the positive-edge graph of the meet coloring has
chromatic number at most 2^ℵ₀. Consequently, for every regular
κ > 2^ℵ₀ and any κ branches, there is a zero-homogeneous κ-subfamily.

*Proof.* A level i on branch a is a positive split if some other
branch agrees below i, differs at i, and the common node has positive
color. Two distinct positive splitting levels on a cannot have the
same color: the earlier and later splitting witnesses, together with a,
would form a monochromatic positive triangle (O3′, step 1).

Define the signature S(a) ⊆ ω by putting n in S(a) exactly when there
is a positive split of color n on a and a takes bit 1 there. For any
pair a,b with positive meet color n, its meet is a positive splitting
node on each branch. Their bits are opposite. By uniqueness of the
positive split of color n on each branch, exactly one signature
contains n. Therefore equal signatures imply color zero. There are
at most 2^ℵ₀ signatures, so regularity and pigeonhole give the claimed
κ-sized zero set. No bound on |I|, the number of nodes, the cofinality
of the height, or the number of branches at an individual level is
needed. ∎

Equivalently, each positive color class is a disjoint union of complete
bipartite graphs: distinct splitting nodes with a fixed positive color
cannot be comparable in the generated tree. Its two sides at a node
are the two possible next bits. The signature combines one proper
2-coloring per positive color class. This is an elementary structural
obstruction, not a priority claim.

**Consequences.** O3, O3′, O5 and O6 are superseded as obstructions
to binary meet witnesses above the continuum. In particular, O4's
binary tree question has a negative answer in *every* residual model,
not merely in the constant-value Easton product. It also fails in the
strong-limit residual case and under GCH, where the classical negative
relation is already true. Thus this is an obstruction to a proof
method, not to the negative relation itself. The local multiway tree
product in Claim R is not ruled out: its local color depends on the
two successor labels, not just the common node, and its positive color
graphs need not be bipartite. More generally, any witness above the
continuum must have at least one non-bipartite positive color graph,
and after deleting any finitely many positive colors, some remaining
color must be non-bipartite (by the finite Dushnik–Miller thinning
argument in the caliber note).

Lean implementation: `posSplits_color_inj`, `bitSignature_separates`,
and `homogeneous_or_triangle_above_continuum` in
`Erdos1218/FirstDifference.lean`. The new claims await CI; the earlier
O3′ proof was already verified. No registry targets changed.

Prior context: the local biclique cover viewpoint is in
[the caliber note](CALIBER-AND-COHEN-PRESERVATION.md); terminology
appears in [Pinto, Biclique Covers and Partitions](https://arxiv.org/abs/1307.6363).
No originality claim is made.


### Exact cofinality threshold (paper)

For every infinite cardinal κ, a binary meet-node witness with κ
distinct branches exists **if and only if cf κ ≤ 2^ℵ₀**.

Necessity: the signature proof works with the weaker assumption
2^ℵ₀ < cf κ, since a union of fewer than cf κ sets of size <κ cannot
have size κ. This strengthening is the Lean candidate
`homogeneous_or_triangle_above_continuum_cof`.

Sufficiency: partition κ into cf κ nonempty sets A_t, each of size
less than κ (for κ regular use singletons). Choose distinct binary
reals r_t for t < cf κ, possible by the cardinal assumption. Label
every member of A_t by a branch whose first ω bits are r_t and whose
remaining bits uniquely identify that member. For instance the
suffix can have length κ, using a single 1 at a distinct coordinate
for each member. Color a meet at finite level n by n+1 and any meet
at level ≥ω by zero. Three branches cannot form a positive
monochromatic triangle, since at a binary split only two next bits
exist. Two branches from different A_t have positive color and two
from the same A_t have color zero. Thus every zero-homogeneous set
lies in one A_t and has size <κ. The branches are distinct even in
the singular case. No extra assumptions.

In particular the binary-meet method has an exact ZFC scope: at a
regular cardinal it works precisely up to the continuum. It cannot
be repaired by changing the ordinal height or node labels.

### Multiway generalization: where the tree route can still work (paper)

Let branches pass through a tree whose nodes may have arbitrarily
many children, and let the color of a pair be a symmetric function
of their meet node and the two distinct children they take there.
For node s and positive color n, let H(s,n) be the graph on the
realized children, with edges exactly the pairs of child labels
receiving color n. If the global coloring has no positive
monochromatic triangle, each H(s,n) is triangle-free.

Call s n-active on a branch if its child at s has an n-neighbor in
H(s,n). A branch cannot have two n-active nodes s<t: choose a
branch b leaving at s along an n-neighbor child, and c leaving at t
along an n-neighbor child. Then (a,b) and (b,c) receive color n
at s, while (a,c) receives color n at t. This is forbidden.

Suppose every H(s,n) admits a proper coloring into a fixed set of
size τ_n (τ_n≥2). For each branch a record, at coordinate n, the
local proper color of its child at its unique n-active node,
defaulting to an arbitrary value if none exists. Whenever a,b
receive color n, their n-active node is their common meet; local
properness makes the signatures different. Therefore the global
positive-edge graph satisfies

    χ(G_+) ≤ ∏_{n≥1} τ_n.

This includes arbitrary heights, mixed alphabets, and arbitrary
dependence of local edge colors on the node. In particular if all
local positive graphs have chromatic numbers bounded by one
infinite μ, the global chromatic number is ≤ μ^ℵ₀. Under small
continuum at ℵ_ω, for each finite m, ℵ_m^ℵ₀ < κ. Hence a successful
multiway tree witness at κ must have local positive color graphs
of unbounded chromatic number below λ (or a graph of chromatic
number ≥λ). More precisely for every μ<λ, infinitely many positive
colors must have some local graph of chromatic number >μ: if only
finitely many do, use Dushnik–Miller to thin to a κ-set independent
in those global colors and then apply the signature proof to the
remaining colors. One may retain the original active-node
signatures when restricting the family.

This yields an additional obstruction to Claim R and all its
node-dependent variants, rather than a construction of the
required high-chromatic local graphs. In particular replacing
binary splits by boundedly many alternatives or by local graphs
with uniformly bounded chromatic number does not fix the problem.
The multiway result and the converse at the cofinality threshold
are paper proofs, not yet Lean-checked.
