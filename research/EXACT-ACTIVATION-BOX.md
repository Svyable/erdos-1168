# Exact activation criterion: what the row-selection construction still needs

Status: Lean candidate, exact-head CI required. The original ZFC problem is
not solved. This analysis complements (does not edit or depend on) active
PR #42, rowwise independent-box covers.

Put κ=ℵ_(ω+1). Let X_n carry symmetric irreflexive triangle-free graphs
and let P(β,n) be nonempty allowed sets, for β<κ. For an independent box
D=∏D_n define

    B_D = { β<κ : for every n, P(β,n) ∩ D_n is nonempty }.

Then **every** coordinatewise allowed selection r_β(n)∈P(β,n) has an
edge at some coordinate on every κ-sized vertex set iff every independent
box D has |B_D|<κ. This is an exact criterion for robustness to arbitrary
choices, not a characterization of existence of one successful selection.

Proof: If |B_D|=κ, select a row inside D at every β∈B_D; elsewhere use
any allowed row. This is a counterexample to robustness. Conversely,
if an allowed selection has a κ-sized edge-free family Y, its coordinate
projections are independent (irreflexivity handles repeated vertices),
and Y⊆B_D, contradiction.

Together with the existing least-adjacency reduction, the small-bad-box
criterion yields the negative partition relation. No hypothesis about
the sizes of the alphabets is needed beyond the nonemptiness and graph
conditions; constructing appropriate P remains the challenge.

## Actual activation schedule instead of universal rowwise hits

If P(β,n) is the complement of the union of envelopes H_a(n) over the
labels active at (β,n), its intersection with D_n is empty exactly when

    D_n ⊆ ⋃_{a active at (β,n)} H_a(n).

Thus it suffices that for each independent box there is a bound t<κ
such that for every β>t there is at least ONE coordinate n where this
containment holds. Local avoidance must still hold for every β,n.

This avoids a universal infinitely-often hit by an individual label,
a common envelope, or a designated ≤ℵω subfamily per box. Under the
specific activation schedule from PR #42, the rowwise hypothesis implies
this tail condition: if no coordinate union covers the box, choose a
row outside all active labels at each coordinate; after β exceeds the
bound on its small subfamily, each label in that subfamily is eventually
active, contradicting rowwise capture. Empty-coordinate boxes are
trivial. This implication is a paper observation, not a Comparator
target. No strict weakening or new arithmetic regime is asserted.

Conversely, for nonempty P, failure of the tail condition at unboundedly
many vertices for one D permits a bad allowed selection, by regularity
of κ and choice. This is the precise limit of the arbitrary-row
selection method; it does not rule out a cleverly coordinated selection.

## Next proof obligation

Construct locally avoidable active unions satisfying the tail criterion
in the residual arithmetic regimes. Rather than prove a global club
base of size κ or a cofinal slalom family, it is enough to rule out a
single independent box surviving all coordinates at unboundedly many
vertices. No such ZFC construction is supplied in this PR.

Sources: [Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625), the
classical free-cover formulation and PR #42. This is an elementary
choice/box reduction, not a priority assertion. Three theorem and six
definition targets; no new dependencies, local Lean execution or
external submissions. The independent axiom audit and Comparator
must pass before calling the proof verified.
