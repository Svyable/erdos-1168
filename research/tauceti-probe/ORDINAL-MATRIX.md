# Direct Boolean ordinal matrix and bounded truth bridge

AI-assisted, 2026-12-07. This is an independent shorter dependency
route through the Easton decision-range theorem. Lean candidates
are subject to fresh CI. No full model of forcing or solution of
Erdős 1168 is claimed.

## 1. Remove unnecessary hypotheses

Let e:P×Q→B be a dense completion map. At a starting condition
(p₀,q₀), suppose a matrix M:I×X→B satisfies the localized
single-valuedness condition
    e(p₀,q₀) ∧ M(i,x) ∧ M(i,y)=0 whenever x≠y.

Define a decision relation d_i(p,q,x) by
p≤p₀, q≤q₀ and e(p,q)≤M(i,x). A common extension of two
compatible deciding pairs has a nonzero image below their
two coefficients and the initial condition; hence the values
must agree. For q≤q₀, a coefficient meets e(p₀,q) nontrivially
iff there is a deciding pair below (p₀,q), by density.

The Easton theorem now applies directly, without extracting
names, using mixing, assuming totality, or even requiring an
extensional coding map. For |I|≤μ, antichain bound μ for P,
and <μ⁺-closure for Q, obtain a tail strengthening q and a
single S⊆X of size ≤μ so that every M(i,x), x∉S, meets
e(p₀,q) in zero. If cf(X)>μ, choose z not below any member
of S. Distributivity gives
    e(p₀,q) ∧ sup_{i,x≥z} M(i,x)=0.
Thus the original condition cannot be below every threshold
join. This is a no-cofinality theorem for even partial
single-valued Boolean relations.

## 2. Actual ground ordinals

For i in o.ToType, use the pre-set code (i.toOrd.val).toPSet
from Mathlib's ZFC ordinal development. Extensional equality
implies equality of ranks, and rank_toPSet identifies the
rank with the original ordinal. Thus the code is injective
modulo extensional equivalence. mem_toPSet_iff and the rank
identity show that membership of the codes is exactly strict
order on o.ToType.

Use actual Kuratowski pre-set pair codes in the Boolean
membership matrix of an arbitrary graph name F. The direct
matrix theorem now rules out a cofinal canonical ordinal
graph under the local functionality inequality alone.
This route is independent of the earlier FunctionGraphs
module, and does not need its coordinate extraction.

## 3. Bounded formula semantics

Fix a domain D of names, containing canonical names c(x)
for all x∈X, and a Boolean-valued predicate F on D with
eqVal(d,e)∧F(d)≤F(e).
The membership value of a name in check(X) is the join of
its equality values with the canonical members. Distribute
finite meet over this join. The two exact evaluation rules are
    sup_{d∈D} (||d∈check(X)|| ∧ F(d)) = sup_{x∈X} F(c(x)),
    inf_{d∈D} (||d∈check(X)|| → F(d)) = inf_{x∈X} F(c(x)).
One direction uses extensionality; the other evaluates at the
canonical members themselves, whose membership value is 1.

The actual Tau Ceti BName.truth predicate of a first-order
formula with its final bound variable varying satisfies the
extensionality assumption by inf_truth_le_truth. This yields
formula-level versions of both reductions for every such
domain D; there is no implicit full-universe quantification.

Remaining: wire the explicit graph functionality and cofinality
inequalities to specific bounded formulas, including ordered-pair
definability and canonical pair semantics. Then prove the needed
truth/quotient transfer or Boolean-model preservation statement.
We have not proved that an arbitrary domain D models ZFC or
that the entire ground-model cardinal-preservation argument
is Lean-certified. The older mixing route remains useful when
actual coordinate names are wanted.

## Verification

Seven axiom reports in OrdinalMatrix.lean and six in
BoundedTruth.lean. Same audited nightly, exact transitive pins,
no root toolchain changes. The dependent BooleanDecisions
density proof also receives the explicit existential wrapper
fix observed in CI run 47835780241.

Sources:
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/BName/Truth.lean
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/BName/Check.lean
- https://github.com/leanprover-community/mathlib4/blob/9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52/Mathlib/SetTheory/ZFC/Ordinal.lean
