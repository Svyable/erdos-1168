# Almost scheduled guessing: an exact reduction to the existing coloring construction

Status: Lean candidate, exact-head replay pending. Conditional sufficient
criterion, not an unconditional proof of Erdős 1168 and not a priority claim.

Let λ=ℵ_ω, κ=λ⁺, and μ_n=ℵ_n. The existing ScheduledStick theorem
requires at most μ_n many requirements at each vertex β and color n,
each a subset of β of cardinality strictly larger than μ_n⁺.
For every κ-sized X it requires some β∈X and one requirement S at β
with S⊆X.

The new criterion relaxes this to

    for every X of size κ, some β∈X, n and S in F(β,n)
    satisfy |S minus X| < μ_n.

All other local size and multiplicity conditions are unchanged.
This means finite exceptions at n=0 and fewer than ℵ_n at level n.
No assumption that exceptions are bounded in the ordinal order is made.

Proof: every S of size > μ_n⁺ admits μ_n disjoint pieces each of
size μ_n⁺⁺, by infinite cardinal multiplication. Replace each requirement
with those pieces. There are still at most μ_n requirements per bucket.
If fewer than μ_n elements of S are outside X, some piece is wholly
inside X: otherwise one exceptional point from each disjoint piece
would give an injection of μ_n into S minus X. The existing scheduled
free-transversal construction now yields the negative partition relation.
Its triangle-free argument is unchanged.

## What this actually closes

The exact-containment requirement can be replaced by almost containment
without enlarging the local budgets. The existential scheduled principles
are in fact equivalent: exact implies almost (empty exception set),
and the refinement above converts almost to exact. This is not a claim
of a strictly weaker consistency strength, nor a demonstration that
almost guessing is easier to construct in every universe. It exposes
a more flexible form of the same sufficient principle.

The remaining direct task is a ZFC construction of the almost-guessing
schedule, especially when 2^ω<κ and 2^λ>κ. Merely having each local
intersection nonempty or large is not enough: the exceptional set
must satisfy the strict local bound. Likewise a fixed finite n cannot
cover every large X by the uniform backward-degree obstruction in
WEAKER-HYPOTHESES.md §3. Any successful schedule must genuinely exploit
unbounded local cardinal budgets.

Prior art: [Garti–Hayut–Shelah, arXiv:2502.16625v2](https://arxiv.org/abs/2502.16625),
Theorem 3.3 (stick sufficient); existing ScheduledStick.lean and
WEAKER-HYPOTHESES.md §2. The disjoint-piece argument is elementary and
not asserted to be novel in the literature.

Independent Challenge matches three theorem targets (splitting,
exception avoidance, conditional negative arrow) and two definitions.
No external dependencies added, no local execution, no registry or
upstream submission. The original open assertion remains unchanged.
