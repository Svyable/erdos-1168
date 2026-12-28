# Binary meet colorings: exact scope and multiway obstruction

AI-assisted research, 2026-12-06. Isolated from PR #20 to permit clean CI. No solution of Erdős 1168 or priority claim.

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


### Exact cofinality threshold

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
The multiway tree argument remains a paper proof.

### Lean scope and the remaining question

`Erdos1218/CofinalPairLift.lean` proves the exact distinct-branch
threshold in universe zero. Its general pair lift works in every
universe. Choose a cofinal set of minimum size and send each vertex
to a member above it. The image of a full set stays cofinal. Colour
collapsed pairs zero, so a positive triangle projects to three distinct
vertices. A full zero set would project to a full zero set.

At ℵ_(ω+1) the cofinality is the cardinal itself. The general lift
therefore needs the very witness sought in problem 1168. The binary
construction supplies it exactly when the continuum reaches ℵ_(ω+1).

`Erdos1218/ChromaticStars.lean` gives a further necessary condition
when the continuum is smaller. In any full set, take proper real
labels for every positive colour that admits them. Countably many
real labels form a single real code. A full fibre avoids all these
colours at once. The large-star theorem supplies a centre with a full
neighbourhood in a remaining colour. Repeat inside that neighbourhood.
Each chosen colour needs more than continuum many labels on the
current set, and triangle-freeness prevents its reuse. The general
theorem allows different palettes at each stage provided the product
at that stage has size at most the predecessor cardinal.

This gives no witness in the remaining case. The construction needs
no common point of all the nested sets. No priority claim is made.
