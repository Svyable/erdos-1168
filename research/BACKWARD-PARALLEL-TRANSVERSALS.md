# Parallel sparse-failure embeddings: sharpen the backward threshold

AI-assisted paper argument and Lean candidate, not a priority claim. The
mathematical statement is independent of the open Erdős 1168 problem.

## Local matching lemma

Let ρ be infinite, let L have cardinality ρ⁺, and let V have size ≥ρ⁺.
Every x∈V forbids a set B(x)⊂L of size strictly less than ρ. There is an
injection g:L→V such that fewer than ρ labels t fail (t∈B(g(t))).

Well-order L in type ρ⁺. At each t choose an unused point x with t∉B(x)
if possible, otherwise any unused point. Such an unused point always exists:
the previously used points have size ≤ρ. Suppose at least ρ labels fail.
Choose ρ failing labels; take the union of the points used strictly before
each of those stages. It has cardinal at most ρ·ρ=ρ. Choose x outside that
union. At each chosen failure stage x was unused, so failure of the greedy
rule means that label belongs to B(x). This contradicts |B(x)|<ρ.
Neither ρ nor any cardinal below it needs to be regular.

## Parallel construction

Let μ be infinite, μ<ρ, and let (W_i) be disjoint blocks on a well-ordered
index I with |I|≤ρ and |I_{<i}|<ρ for each i. Each W_i has size at least ρ⁺.
Assume every later vertex has at most μ forbidden neighbors in each
earlier block. At step i, suppose injections g_j:L→W_j have been defined
for every j<i, with L of size ρ⁺. For x∈W_i declare a label forbidden
if some earlier g_j(t) has a forbidden edge to x.

For each j<i at most μ labels are forbidden because g_j is injective.
The union has cardinal at most |I_{<i}|·μ <ρ: both factors are strictly
below ρ, μ is infinite, and their product is at most max(|I_{<i}|,μ).
Apply the local matching lemma to choose g_i, whose failure set F_i
has size <ρ. The union of F_i over i∈I has size ≤ρ·ρ=ρ. Select one
label t outside that union. Then i↦g_i(t) is a positive transversal.
Disjointness ensures injectivity. This argument permits singular ρ.

## Consequence for the two-parameter threshold

For infinite μ and λ, let T_back(μ,λ) be the least universal block
size for a family of exactly λ blocks in initial-ordinal order,
with backward forbidden neighborhoods of size ≤μ.

Choose ρ=max(μ⁺,λ). The hypotheses on predecessors hold automatically.
Therefore

    max(μ⁺⁺, λ) ≤ T_back(μ,λ) ≤ max(μ⁺⁺, λ⁺).

The lower bound μ⁺⁺ uses disjoint copies of the initial ordinal of μ⁺:
a positive edge from an earlier to a later block requires strict descent
in height. Earlier forbidden neighborhoods are initial segments of size
≤μ. Any infinite index sequence forces impossible descent. This covers
every lower block bound ≤μ⁺. The lower bound λ uses copies of the initial
ordinal of κ for κ<λ and forbids equal labels, so a transversal implies
an impossible injection λ→κ. The case κ=0 is also obstructed by empty
blocks. Both witnesses may use only binary colors; they do not imply a
triangle-free positive-color witness for Erdős 1168.

In particular λ≤μ⁺ gives the exact threshold μ⁺⁺ (including λ=μ⁺, not
covered by the old λ≤μ upper argument). For λ≥μ⁺⁺ only the adjacent
cardinals λ and λ⁺ remain. The surviving-label proof uses λ<|L| and
strict predecessor-product bounds. At |L|=λ, it cannot rule out exhaustion
of all labels. That limitation is not a lower-bound proof.

## Verification scope

BackwardParallelTransversals.lean formalizes the sparse-failure embedding,
the parallel recursion, and the sharpened sufficient bound. Challenge
states the last two independently; Comparator selects them. The generalized
lower witnesses and exact corollaries are paper consequences at this
revision. Fresh CI required. Classical context: EHMR, *Set mappings*
(https://www.cambridge.org/core/books/abs/set-theory/set-mappings/67DC7A6759724640AF8D73ABA75C93F4).
A targeted search does not settle whether this precise parallel construction
or its threshold has appeared before. Do not claim novelty.

## Closing the boundary (paper proof; new Lean candidate)

The open adjacent-cardinal interval above is closed by a future-block
obstruction. Let I have initial ordinal θ and choose any index i₀. Its
strict tail A has cardinal θ (the complementary initial segment has
cardinality <θ). Use W_i={i}×A, and forbid precisely the edge between
(i₀,a) and any vertex of W_a. Every backward neighborhood in a fixed
earlier block has at most one vertex. Selecting (i₀,a) forces a forbidden
edge to the selected vertex in W_a. Thus κ≤θ fails, even at degree one.
Together with the generalized ordinal-height witness and the parallel
upper bound, the exact least sufficient κ is max(μ⁺⁺,θ⁺) for infinite μ,θ.
The two independent obstructions work with binary colors. The formal
candidate in BackwardExactThreshold.lean is selected in Comparator.
CI remains required; no novelty or parent-problem solution asserted.

## Positive finite degree bounds (strengthened candidate)

The exact theorem now permits **every positive cardinal μ**, not only
infinite ones, when the block count θ is infinite. The multiplication
bound is Cardinal.mul_lt_of_lt: if ρ is infinite and both factors are <ρ,
the product is <ρ even if either or both factors are finite. In the parallel
lemma replace the redundant assumption ℵ₀≤μ by ℵ₀≤ρ. In the exact theorem,
if μ is finite then μ⁺⁺ is finite and dominated by θ⁺; the one-neighbor
future-block obstruction supplies necessity. Thus for every finite positive
μ, the exact threshold is θ⁺, including θ=ℵ₀. The zero-degree case is
separate: all cross-pairs are allowed, so the threshold is 1. For a finite
number n≥2 of blocks, reverse greedy selection suffices at κ>(n−1)μ;
sharpness is obtained by blocks consisting of n−1 label groups each of
size μ, with equal labels forbidden. The finite-block and zero-degree
statements are paper consequences only at this revision.
