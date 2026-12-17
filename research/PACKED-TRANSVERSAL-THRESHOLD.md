# Disjoint refinement and full-cardinal packing

AI-assisted paper proof and Lean candidate, not a claim of novelty or
a solution of Erdős 1168. Stacked on the asymmetric exact threshold.

Let θ be infinite and μ,ν positive. Suppose each of θ initial-ordinal
indexed sets W_i has size at least κ, where κ is infinite. The W_i need
not be disjoint. Require the same backward and forward zero-neighborhood
bounds μ and ν as in the disjoint-block problem.

The universal guarantee of κ vertex-disjoint positive transversals
has exactly the same threshold as one transversal with disjoint blocks:
min(max(μ⁺⁺,θ⁺),max(ν⁺,θ)). In a packing, different labels and different
blocks always select different vertices, encoded by a jointly injective
map κ×θ→V. We do not require the union of all transversals to be independent.

Proof: a κ-sized family of sets of size ≥κ admits a disjoint refinement
of exact size κ. Index the requests (set index, label) by a subset of the
initial ordinal of κ, using κ·κ=κ. Greedily select a fresh point at each
request; strictly fewer than κ vertices have been used at any stage.
No regularity of κ is needed. The chosen ranges are pairwise disjoint
subsets of cardinal κ. Apply this lemma to the κ·θ requests (t,i)
with sets W_i. Under either sufficient directional threshold, θ≤κ.
Thus there are κ many disjoint block families U_(t,i) of size κ.
The zero-neighborhood bounds are hereditary under taking subsets.
For each t independently apply the asymmetric theorem to its family.
The resulting joint choice is injective by disjointness of all U_(t,i).
Conversely any packing yields one positive transversal, so the previous
disjoint-block obstructions apply unchanged.

This is stronger than the original existence guarantee: it simultaneously
removes disjointness and provides a full-cardinal packing. The construction
is a standard disjoint-refinement argument; priority is not asserted.
The statement is intentionally restricted to positive degree bounds and
infinite κ,θ. With a zero directional bound all cross-pairs are allowed;
overlapping sets still require θ≤κ for the universal injective guarantee.
The formal candidate selects the refinement lemma and packing equivalence
in the main Comparator. The focused profile remains unchanged until
these stronger statements have exact-head verification.
