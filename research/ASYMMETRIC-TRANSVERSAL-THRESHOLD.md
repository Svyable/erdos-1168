# Exact asymmetric directional independent transversal thresholds

Paper proof and Lean candidate. AI-assisted. No priority or parent Erdős
solution claim. The statement uses infinite block count θ, initial-ordinal
indexing, and positive (possibly finite) cardinal bounds μ backward and
ν forward. The common lower block-size bound is κ.

**Theorem.** The exact universal threshold is

    min(max(μ⁺⁺, θ⁺), max(ν⁺, θ)).

Both upper bounds follow from the one-sided guarantees (PRs #15 and #18).
For necessity, first note θ≤κ: if κ<θ, take θ disjoint blocks with κ
labels each, and forbid equal labels across blocks. Both directional
neighborhoods have size ≤1. A transversal would inject θ into κ.

If ν<κ, the forward sufficient criterion already holds. Otherwise κ≤ν.
Every family satisfying the backward bound can be thinned blockwise to
exact cardinality κ; disjointness and the backward bound survive thinning.
Every forward forbidden neighborhood is then at most κ≤ν, automatically.
If the asymmetric guarantee holds, it therefore gives the backward
guarantee on arbitrary families. The backward exact theorem implies
μ⁺⁺≤κ and θ⁺≤κ. This proves necessity.

The key reduction is exact-size thinning, not an assumption that the
forward and backward obstructions interact independently. There is no
new arithmetic or set-theoretic hypothesis. The former equal-bound
forward theorem is generalized to every positive degree bound, retaining
its old statement as a wrapper. All existing Comparator targets are
preserved. The new independent targets are the positive forward theorem
and the asymmetric equivalence. The local thinning lemma is audited.

The one-neighbor star obstruction is also formalized in PR #15's
backward_star_obstruction; acknowledge that parallel contribution.
The backward theorem in PR #18 and this stacked PR still require
fresh independent verification. Finite block counts and zero bounds
are separate cases and not part of these Lean statements.
