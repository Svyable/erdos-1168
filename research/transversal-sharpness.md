# A sharp boundary for the countable backward-zero transversal

This is a counterexample to a proposed strengthening of
[`positive_transversal`](../Erdos1218/TransversalObstruction.lean), not to Erdős 1168
or corrected Erdős 1218. It uses ZFC and makes no priority claim.

Let μ be infinite and let κ be the initial ordinal of μ⁺. Use countably many disjoint
blocks Wᵢ = {i} × κ. Within a block put color zero. Between (i,α) and (j,β) with i < j,
put color i+1 if β < α, and zero otherwise. Define the reverse order by symmetry.

- **Backward neighborhoods meet the bound.** For x=(j,β) and i<j, its zero neighbors in
  Wᵢ have heights α≤β. The initial segment β+1 has cardinal at most μ.
- **Positive colors are triangle-free.** A positive triangle would use distinct blocks
  i<j<k. If positive, edges ij and jk have different colors i+1 and j+1.
- **No countable positive transversal.** Choosing one vertex per block with all pairs
  positive would give α₀>α₁>α₂>⋯. More generally, any infinite all-positive set would
  meet infinitely many distinct blocks and give such a descent along increasing block
  indices. The witness has large zero-homogeneous sets (each whole block).
- **Every finite subfamily works.** List its blocks in increasing order and use finite
  heights N−1,…,0. Thus finite satisfiability alone cannot justify the countable step.

Consequently replacing `succ μ < #(W i)` by `succ μ ≤ #(W i)` is false even for
backward-only neighborhoods and triangle-free positive colors. It also refutes using
the weaker bound in the contradiction lemma when every injective sequence has a zero
edge. The hand proof above specializes the order to κ; the companion Lean file checks
the color rule, finite prefixes and impossibility of infinite descent for any
well-founded height order. [The cardinal witness](CardinalTransversalWitness.lean) also checks the exact block sizes, the bound on each backward neighborhood, disjointness, and failure using the same `Sym2` colors as the original theorem. Its declarations use only the standard Lean axioms.

Replay (Lean 4.35.0-rc2, no mathlib cache required):

    lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic Mathlib.Data.Sym.Sym2
    lake env lean -R research -o research/TransversalSharpness.olean research/TransversalSharpness.lean
    lake env bash -c 'LEAN_PATH="research:$LEAN_PATH" lean -R research research/CardinalTransversalWitness.lean'

For DeepMind: this is a useful regression alongside the local zero-neighborhood lemma,
not a reason to change the upstream 1168 status or to submit a standalone priority
claim. The separate positive target remains the conditional stick theorem of
[Garti–Hayut–Shelah, Theorem 3.3](https://arxiv.org/abs/2502.16625).
