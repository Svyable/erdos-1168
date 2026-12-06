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
The collision witness above gives the additional lower bound λ.
The existing free-transversal theorem applied with ν=max(μ,λ) gives
a sufficient bound ν⁺⁺, by taking the union of all backward neighborhoods.
Thus the candidate research interval is

    max(μ⁺⁺, λ) ≤ T_backward(μ,λ) ≤ (max(μ,λ))⁺⁺.

No claim that these bounds meet for λ>μ. The direct greedy argument is
invalid for backward-only bounds: a previously selected vertex may have
an unbounded forbidden neighborhood in a later block. A reduction that
simply reverses an infinite well-order also destroys well-foundedness.

Relevant background: [EHMR, Set mappings](https://www.cambridge.org/core/books/abs/set-theory/set-mappings/67DC7A6759724640AF8D73ABA75C93F4)
and [Loh–Sudakov, Independent transversals in locally sparse graphs](https://arxiv.org/abs/0706.2124)
(finite setting, not the theorem above). A targeted literature search does
not establish originality; retain attribution and do not claim priority.
