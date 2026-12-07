# Reduction attack: exact forward threshold and binary compression

Candidate mathematics, not a claimed new result in the literature. Lean and
independent Comparator verification are pending. This is a local independent
transversal theorem, not a solution of Erdős 1168.

Let μ and λ be infinite cardinals, and let W_i, i < λ (the initial ordinal
of λ), be pairwise disjoint vertex blocks with |W_i| ≥ κ. The forbidden
edges are the zero-colored unordered pairs. Suppose every earlier vertex
has at most μ forbidden neighbors in each later block. We may additionally
require the reverse bound.

**Exact threshold:** the universal guarantee of a positive transversal is
equivalent to μ < κ and λ ≤ κ, with or without the reverse bounds.

Upper bound: at step i choose outside the union of the forbidden
neighborhoods of the earlier selections. The union has size at most |i|·μ,
which is at most ν = max(|i|,μ), since ν is infinite. Since i is below the
initial ordinal λ, |i| < λ ≤ κ and μ < κ, so ν < κ. Thus there is a fresh
vertex. This works for singular λ and κ without regularity or GCH. The
local greedy lemma actually needs only |I_{<i}|·μ < |W_i| at each step.
It does not need a global bound on the number of blocks.

Lower bound 1: if κ ≤ μ, blocks of size μ with every pair forbidden
satisfy both directional bounds, but cannot have a positive transversal.

Lower bound 2: if λ > κ, take W_i = {i} × κ and forbid equal labels.
Every cross-block forbidden neighborhood has at most one element. Any
transversal would induce an injection λ → κ, impossible. This witness
meets BOTH directional bounds. Hence the block-count barrier is independent
of the degree barrier. Both witnesses are binary.

With two-sided bounds, any family of cardinality λ can be reindexed
by its initial ordinal; the proof is invariant under that reindexing.
The forward-only statement must retain its original order, so the
initial-ordinal hypothesis is explicit. The Lean candidate states the
initial-ordinal result, not the unrestricted reindexing corollary.

## Reduction to a binary graph

Replace each natural color c by 0 if c=0 and 1 otherwise. All local
forbidden neighborhoods and all positive transversal tests are unchanged.
Thus the universal forward guarantee is exactly equivalent to its binary
restriction. This reduction cannot be used to solve Erdős 1168: collapsing
positive colors may create a positive monochromatic triangle. In particular
one cannot transfer binary graph certificates directly into the countable
triangle-free color partition problem.

## Remaining backward-only attack

For λ ≤ μ the already verified PR #11 threshold is μ⁺⁺; its universal
form includes the countable witness. For arbitrary λ initial ordinal,
a descending ordinal-height counterexample (height μ⁺, positive edge
from earlier to later iff height decreases) gives the same lower bound;
any infinite increasing sequence of indices forces infinite descent.
A stronger one-sided star obstruction gives the strict lower bound κ > λ. Take every block to have labels from the set of nonzero indices j < λ. The initial block has one vertex x_j for each later block j. Forbid exactly the pairs between x_j and every vertex in block j. Every backward neighborhood has size at most one: for a later vertex in block j, only x_j is forbidden, and only in the initial block. Yet any transversal selects some x_j in the initial block, and then cannot select anything in block j. The nonzero indices have cardinality λ since λ is infinite. Thus the universal guarantee fails already at κ = λ, including when μ is finite but positive. The Lean candidate `backward_star_obstruction` proves the construction for any distinguished index a, with block cardinality |Ioi a|.
The existing free-transversal theorem applied with ν=max(μ,λ) gives
a sufficient bound ν⁺⁺, by taking the union of all backward neighborhoods.
Thus the candidate research interval is

    max(μ⁺⁺, λ⁺) ≤ T_backward(μ,λ) ≤ (max(μ,λ))⁺⁺.

For λ > μ the two candidates from these elementary bounds are λ⁺ and λ⁺⁺. The pressing-down argument below selects λ⁺. The direct greedy argument is
invalid for backward-only bounds: a previously selected vertex may have
an unbounded forbidden neighborhood in a later block. A reduction that
simply reverses an infinite well-order also destroys well-foundedness.

## Closing the backward-only interval: pressing down on candidate ranks

**Paper theorem (Lean verification of this upper bound is pending).** For
infinite μ and λ, for exactly λ blocks indexed by its initial ordinal,

    T_backward(μ,λ) = max(μ⁺⁺, λ⁺).

The preceding descending-height and star examples give necessity. For λ ≤ μ,
the already checked free-transversal theorem gives sufficiency. Suppose
μ < λ. It is enough to treat κ = λ⁺, since larger blocks can be restricted
to κ-element subsets.

In each block W_i choose distinct candidates x(i,α), α < κ.
For j < λ and α < κ put

    B_j(α) = { β < κ : ∃ i < j, c({x(i,β), x(j,α)}) = 0 }.

By the backward-neighborhood hypothesis and injectivity of the candidate
enumerations, |B_j(α)| ≤ |j|·μ ≤ ν_j := max(|j|,μ) < λ.
In particular the estimate is on the union of the forbidden candidate
ranks, not on the union of all vertices in the blocks.

Let ρ_j = ν_j⁺, a regular cardinal satisfying ρ_j ≤ λ < κ.
The set S_j of α < κ with cf(α) = ρ_j is stationary in κ: any club C
contains the supremum of a strictly increasing continuous sequence of
length ρ_j in C. This supremum lies below κ by regularity, belongs to C
by closure, and has cofinality ρ_j by regularity of ρ_j.

For each α ∈ S_j the set B_j(α) ∩ α has cardinality less than cf(α),
so it is bounded in α. Choose b_j(α) < α with
B_j(α) ∩ α ⊆ b_j(α)+1. Fodor's lemma gives a stationary (hence unbounded)
subset U_j ⊆ S_j and a single b_j < κ such that b_j(α) = b_j on U_j.
The stationary subsets need not intersect.

Since λ < κ = cf(κ), b* = sup_{j<λ} (b_j+1) < κ.
Recursively choose α_j ∈ U_j above b* and all previous α_i, possible
because each U_j is unbounded and there are fewer than κ earlier choices.
For i < j we have b_j < α_i < α_j. If c({x(i,α_i), x(j,α_j)}) = 0,
then α_i ∈ B_j(α_j) ∩ α_j, implying α_i ≤ b_j, a contradiction.
The selected x(j,α_j) are a positive transversal, injective by disjointness.

The argument does not assume λ regular or require a common stationary
subset for all blocks. Initial-ordinal indexing is essential to the
inequality |j| < λ; the same proof works for any well-order of λ blocks
with each proper initial segment of cardinality less than λ. It does not
automatically extend to arbitrary well-orders of cardinality λ with
initial segments of size λ.

Formalization plan: separate the rank-selection lemma (one fixed bound
and one cofinal set per block) from the pressing-down/cofinality argument,
then combine with the existing lower witnesses. Mathlib already provides
`exists_isStationary_preimage_singleton` in
[Mathlib.SetTheory.Cardinal.Cofinality.Club](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/Cardinal/Cofinality/Club.html).
The stationary fixed-cofinality lemma may need a separate proof.
This is a local ZFC transversal result, not a solution to Erdős 1168;
priority has not been checked.

Relevant background: [EHMR, Set mappings](https://www.cambridge.org/core/books/abs/set-theory/set-mappings/67DC7A6759724640AF8D73ABA75C93F4)
and [Loh–Sudakov, Independent transversals in locally sparse graphs](https://arxiv.org/abs/0706.2124)
(finite setting, not the theorem above). A targeted literature search does
not establish originality; retain attribution and do not claim priority.
