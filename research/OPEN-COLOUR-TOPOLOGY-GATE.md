# Open colour classes cannot solve the hard case of Erdős 1168

**Scope.** This rules out a class of constructions, not a negative
partition relation itself. Write λ = ℵω and κ = λ⁺. A witness for
[Erdős 1168](https://www.erdosproblems.com/1168) assigns countably many
colours to unordered pairs of κ vertices; each positive colour is
triangle-free, and colour zero has no clique of size κ. The known
local power-equality and consistency results are described in
[Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625).

## One open neighbourhood per vertex is enough

Let E be a symmetric, irreflexive, triangle-free graph on a set X.
Give X a topology such that each nonempty neighbourhood N(x) is
open. If X has a dense subset D of cardinality at most an infinite
μ, then the graph has a proper vertex colouring with at most μ
colours. For every nonisolated vertex x choose d in D ∩ N(x).
If adjacent vertices x and y choose the same d, they and d form a
triangle, contradiction. Isolated vertices can all use a single
extra colour, and μ+1=μ in cardinal arithmetic. Equivalently:
X is covered by the independent sets N(d), d in D, and its isolated
vertices. This only needs that D meet every nonempty neighbourhood;
joint openness, continuity, Hausdorffness and a shared topology across
edge colours are not required.

## Apply to a countable palette

For each positive colour n let f_n be a proper vertex colouring of
its graph. The single code F(x)=(f_n(x): n<ω) has zero-colour
fibres: two vertices in the same fibre cannot share an edge of
positive colour. If μ^ω < κ and all f_n take at most μ values,
then regularity of κ gives a fibre of size κ. In particular,
making the positive neighbourhoods open in separable topologies
cannot work when κ>2^ℵ₀.

This separable-topology cutoff is exact as an existence statement.
If κ≤2^ℵ₀, inject κ into the binary sequences, and colour each
distinct pair by one plus its first differing bit. Three binary
sequences cannot differ pairwise at the same bit, so there is no
positive monochromatic triangle; colour zero has no edges at all.
For each fixed vertex and bit, the corresponding neighbourhood is
clopen in the subspace topology. The first-difference colouring is
standard; the theorem here records why low-density open topologies
cannot extend it to the hard regime.

## Finite exceptions do not evade the gate

Even if a finite set of positive colours do not admit μ-colour
proper vertex colourings, first remove those colours from a
κ-sized subset. For each exceptional colour apply the classical
[Erdős–Dushnik–Miller theorem](https://fa.ewi.tudelft.nl/~hart/set_theory/material/dushnik_miller-partially_ordered_sets.pdf)
κ → (κ,ω)² to that colour against all other colours. An infinite
clique of the exceptional colour is impossible. Retain a subset of
size κ without that colour and iterate over the finite list. Then
apply the code argument to the remaining colours on the retained
subset. Thus if μ^ω<κ, **infinitely many positive colours must have
chromatic number greater than μ** in any witness. This assertion
also applies inside every κ-sized subset.

When λ=ℵω is strong limit, any fixed infinite μ<λ satisfies
μ^ω≤2^μ<λ. Therefore any witness in the hard strong-limit case
requires arbitrarily large chromatic complexity among its individual
positive colours. For a construction in which all positive
neighbourhoods are open (possibly in different topologies), for
every μ<λ there must be infinitely many colour topologies of
density greater than μ. A refinement with uniformly bounded density,
or with only finitely many high-density colours, cannot close the gap.

## What this leaves open

This is a written obstruction, not a claim of priority, a
formalization of the full partition theorem, or a proof that
topology cannot help. It directs the search toward genuinely
increasing densities or neighbourhoods that a small dense set
does not hit. No strong-limit, large-power case is solved here.

## Verification

`OpenColourGate.lean` checks the neighbourhood-hit coding lemma and
the dependent product palette code using Lean 4.35.0-rc2 with warnings
as errors. Both declarations use only the three standard axioms.
The dense-set wrapper, regular-cardinal application, sharp example,
and finite-exception argument above are written, not Lean-checked.
