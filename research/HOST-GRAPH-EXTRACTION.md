# Host-graph extraction and exact preservation under local SCH

2026-12-08 UTC. AI-assisted paper proof and Lean candidate in
HostExtraction.lean. No priority claim or unconditional resolution.
The forcing application and cardinal specializations are paper-only.

Let λ=ℵω and κ=λ⁺. A host graph is a graph on κ with no κ-sized
independent set. No triangle condition on the host is assumed.

## 1. Universal large-neighbor pool

For every host and every A⊆κ of size κ there is D⊆A of size λ
such that each y∈A\D has λ neighbors in D.

Proof. Recursively choose λ pairwise disjoint maximal independent
sets P_i, each inside A minus the preceding pools. Each has size
≤λ, by the host hypothesis. Their union D has size ≤λ. For any
y∈A\D, maximality of each P_i yields one neighbor x_i∈P_i.
The disjointness gives λ distinct neighbors. Thus D has size λ.
This is independent of any cardinal arithmetic or triangle condition.

## 2. Masked EHR extraction

**Theorem.** If 2^λ=κ, EVERY host graph on κ contains a spanning
subgraph H with no κ-sized independent set whose edges can be
partitioned into countably many triangle-free graphs. All positive
edges of the extracted Erdős 1168 coloring are host edges.

Proof. The local power equality permits an enumeration of the
λ-sized subsets of κ by indices below κ. Use the established
EHR construction of bounded back-neighborhoods and free
transversals, but mask each requirement at stage β by the
host predecessors N(β)∩β.

Specifically, list due requirements S with index(S)<β and S⊆β.
There are ≤λ, so put them into an increasing sequence of
buckets B_n of size ≤ℵ_n whose union contains every due
requirement. In bucket n retain just S for which

    |S∩N(β)| > ℵ_(n+1).

The masked requirements have sufficient size for the previously
proved free-transversal lemma (or the sharper later threshold).
Choose a transversal T_n(β) of size ≤ℵ_n that avoids every
earlier edge of relation n between its points. Intersect with
N(β)∩β. The intersections with all active requirements remain
nonempty because those requirements are already masked.
Assign a positive color n+1 to each selected edge, taking the
least n if several apply. Free transversals prevent positive
monochromatic triangles, just as in EHR.

For a κ-sized A, choose its D from §1. Take β∈A larger than
sup D and index(D), possible by regularity. D is due and
|D∩N(β)|=λ. Some bucket contains D and its mask is active
there. Its selected point lies in A and is a host neighbor
of β. Thus A contains a positive edge. QED.

This is stronger than the usual local-SCH negative arrow in the
sense of a prescribed host constraint, not a removal of SCH.
It may also be stated as an extraction theorem for any host
equipped with a κ-sized indexed family of small sets D such
that every full A has some D⊆A and a sufficiently late β∈A
with λ neighbors in D. The global enumeration is one way
to obtain that family; stick by itself does not immediately
give the neighbor-intersection condition. Finding such a
family without enumerating every λ-set is a concrete target
for extending the method.

Lean candidate extract_of_power_eq proves the masked construction
for the exact cardinal of 1168. The large_neighbor_pool theorem
is formulated for arbitrary infinite μ and no-large-independent-set
hypothesis above μ. The proof adapts EHR1168.lean and the
disjoint-pool machinery of LargeFiberReduction.lean, with no new
axioms intended. The original PR #65 exact head e0792ac passed all four workflows; run 47985998747 audited all four named declarations with only the standard axioms. The refactored catalogue version in this branch requires fresh CI. Independent review is still required.

## 3. Exact preservation of all witnesses by κ-cc forcing under local SCH

Assume the local power equality in the ground model. For a κ-cc
forcing P, the following are equivalent:

(a) P is κ-Knaster;
(b) P forces every ground-model negative 1168 witness to remain
    a witness.

(a)→(b) is the standard compatibility thinning argument: choose
κ distinct possible members of an alleged full zero set, with
conditions forcing membership. If one condition repeats κ times
there is already a ground zero set. Otherwise thin to distinct
conditions and then κ pairwise compatible ones; all corresponding
vertices must be pairwise zero in the ground coloring, contradiction.
κ-cc preserves regularity of κ. Positive triangles are absolute.

For (b)→(a), suppose P is not κ-Knaster. Choose κ distinct
conditions p_α with no κ-sized pairwise compatible subfamily.
Their incompatibility graph is a host. By §2 extract a negative
witness whose positive edges occur only between incompatible
conditions. The set I_G={α:p_α∈G} is zero-homogeneous in every
generic extension.

Some condition forces |I_G|=κ. Otherwise the top condition
forces |I_G|<κ; regularity then forces I_G bounded in κ.
A maximal antichain deciding a bound has size <κ by κ-cc;
the sup of its bounds is <κ, so there is a uniform ground
bound on I_G. But each p_α forces α∈I_G, a contradiction.
Thus P does not force preservation of this witness. QED.

The converse is a destruction statement for at least one witness,
not a claim that every witness is destroyed, nor that the extension
satisfies the positive partition relation. The statement is
conditional on ground local SCH. The corresponding problem in
the arithmetic-failure regime remains open.

## 4. Correction to the rectangle-preservation proposal in PR #58

The weaker-form property RK from ORIENTED-RECTANGLE-CORE.md
actually equals κ-Knaster at strong-limit λ.

For every θ<λ, every host graph on κ contains K_{θ,κ} (not
necessarily induced). This needs no triangle condition. Use D
from §1 and choose a regular uncountable τ<λ with θ≤τ.
Write D as the increasing union of D_m, |D_m|≤ℵ_m.
Each outsider has λ neighbors in D; for some m it has ≥τ
neighbors in D_m. Choose a θ-sized subset of those neighbors.
There are ≤λ possible choices of m and subset (strong limit).
By regularity of κ, one left set is chosen by κ outsiders.
This is the desired rectangle. For θ=0 use the trivial
nonempty-right condition; the forcing application uses θ>0.

If θ=ℵ₀, the same proof only needs |D_m|^ℵ₀<κ for each m.
In the residual case 2^ℵ₀<λ, Hausdorff's finite-successor
power bound gives ℵ_m^ℵ₀=max(ℵ_m,2^ℵ₀)<λ, so this countable
rectangle version also holds outside strong limit. For finite
positive θ no such arithmetic is needed: choose θ distinct
neighbors from D, and there are at most λ finite choices.

Thus a κ-sized set of conditions with no κ compatible subset
has an incompatibility graph in which every κ-sized induced
subgraph contains K_{θ,κ}. This violates RK. Conversely
Knaster implies RK immediately. In the strong-limit regime
the proposed preservation property therefore supplies no
new forcing class. This strengthens the previous caveat
that strictness was unproved.

## 5. Correction to the distributive-normal-ideal proposal in PR #61

At λ of countable cofinality and κ=λ⁺, NO uniform κ-complete
proper ideal J on κ has a countably distributive quotient,
regardless of normality, saturation or precipitousness.

Indeed λ^ℵ₀≥κ by König's theorem. Choose an injection
f:κ→λ^ω. In the quotient P(κ)/J, for each n the set of
conditions that are below one fiber of f_n is dense:
every positive A is partitioned into at most λ<κ fibers,
so some fiber has positive intersection with A, by completeness.
If the quotient were countably distributive, a common
condition would lie modulo J in a single fiber at every n.
Countable completeness allows deletion of the countably many
small exceptions, producing a positive subset of one full
f-fiber. Injectivity makes that fiber at most a singleton,
contrary to uniformity.

In fact the quotient forces a new countable sequence of
elements of λ: the unique coordinate choices f_n of the
generic ultrafilter. No ground tuple can be its value, by the
same completeness and injection argument. More generally
if f:κ→∏ρ_n is an eventually strictly cofinal scale of
length κ with each ρ_n<κ, the generic tuple eventually
dominates every ground product function. For each g choose
a ground bound α beyond which all scale rows dominate g;
then partition the co-bounded tail by the integer cutoff
for that domination. One cell is positive below any condition,
and forces eventual domination. Hence every generic satisfies it.

This closes the countably distributive ideal route entirely
at aleph_(ω+1), not merely the saturated case mentioned in
RIGHT-OVERLAP-QUOTIENT.md. A special simultaneous independence
property for triangle-free graphs is much weaker than full
distributivity, but no construction of a suitable ideal
with that weaker property is known here. The generic-scale
observation alone supplies no coloring witness.

## Scope and prior art

The host extraction uses the classical EHR65 free-transversal
construction, with additional masking and an arithmetic-free
large-neighbor pool argument; its historical priority has
not been established. See the primary paper
https://doi.org/10.1007/BF01886396 and Garti–Hayut–Shelah
https://arxiv.org/html/2502.16625v2 for the known
arithmetic and consistency results. Sections 3–5 are paper
proofs; only the abstract host theorem is a Lean candidate.
No external registry submission or claim of solving 1168.
