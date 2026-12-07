# Easton pure-tail decision range: fresh-value proof

AI-assisted. This note states the mathematical result implemented as
Lean candidates in Easton.lean. The source is subject to the dedicated
Tau Ceti build and standard-axiom gate. The result is a combinatorial
forcing interface, not a construction of generic extensions.

Let P and Q be preorders, stronger conditions smaller. Suppose every
pairwise incompatible subset of P has cardinal at most μ and Q is
<μ⁺-closed. A decision relation d(p,q,x) is consistent if two decisions
at conditions that are compatible in both coordinates have the same
value x. No density or monotonicity of the relation itself is required
for the upper-bound statement.

For fixed p₀∈P and q∈Q, let V_d(q) be the set of x decided by some
(p',q') with p'≤p₀ and q'≤q. These sets decrease under strengthening q.

## One coordinate

Claim: for every q₀ there exists q≤q₀ with |V_d(q)|≤μ.

Suppose not. Recursively for ξ<μ⁺, take a common Q lower bound t≤q₀
of the previous chosen q_η. It exists by <μ⁺-closure; at stage zero
use q₀. Since |V_d(t)|>μ while the previous values form a set of size
≤μ, choose a new x_ξ in V_d(t). Choose witnesses p_ξ≤p₀ and
q_ξ≤t with d(p_ξ,q_ξ,x_ξ). The Q sequence is descending and the
chosen values are pairwise distinct.

For η<ξ, q_ξ≤q_η. If p_ξ and p_η had a common extension, consistency
would give x_ξ=x_η. Thus the P coordinates are pairwise incompatible.
They are distinct (a condition is compatible with itself), giving an
antichain of size μ⁺, a contradiction.

This eliminates the need to formalize a maximal predense front,
Zorn's lemma on partial deciding systems, or a separate termination
argument. The fresh-value proof works even for nondense relations.
For finite μ the one-coordinate result also holds.

## Simultaneous coordinates

Given d_i for i∈I with |I|≤μ, define D_i={q:|V_{d_i}(q)|≤μ}.
The one-coordinate lemma makes each D_i dense, and monotonicity
of V makes D_i downward closed. Tau Ceti's
IsLtClosed.isLtDistributive and IsLtDistributive.isCoinitial_iInter
give q≤q₀ lying in every D_i. This avoids a second transfinite
recursion. If μ is infinite, the union of the possible-value sets
has cardinal at most μ·μ=μ.

Consequently if X is a linear order of cofinality >μ, this union
is not cofinal in X, so there exists an upper threshold beyond
which no such decision can occur. This is the abstract Easton
cofinality-preservation ingredient.

## Application and limitations

For a full-support product over GCH, the earlier Cohen module
gives the finite-prefix antichain bound μ=ℵ_n (via Erdős–Rado),
and the coordinatewise closure of the tail gives <ℵ_{n+1}-closure.
Apply the abstract lemma with these P and Q, and decision coordinates
for the purported cofinal map of length ≤ℵ_n. Once the decision
interface is connected to actual names, the conclusion precludes
that map from being cofinal in any ground order of cofinality >ℵ_n.

The proof is uniform in the site sets and does not rely on a
generalized Δ-system lemma. It is not a proof that actual names
have the stated consistency and density properties in the
formal model; those remain to be connected. No independent
priority or resolution of Erdős 1168 is claimed.

## Lean audit targets

- values_mono
- single_value_bound
- simultaneous_value_bound
- product_range_bound
- product_range_not_cofinal

The imported Tau Ceti declarations are from the audited
main-2026-12-06 snapshot:
https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/Distributive.lean
