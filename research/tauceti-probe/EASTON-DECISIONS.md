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


## Boolean-valued interpretation (new module BooleanDecisions.lean)

Let B be a complete Boolean algebra and e:P×Q→B be a Tau Ceti
CompletionMap (nonzero, monotone, dense, reflecting compatibility).
For actual Boolean names t_i and ground codes c:X→PSet that are
injective modulo PSet.Equiv, set

    d_i(p,q,x) :⇔ e(p,q) ≤ ⟦t_i = check(c(x))⟧.

Consistency is no longer an assumed property of the relation. It
follows from the actual eqVal_trans, eqVal_comm and
eqVal_toBName_of_not_equiv theorems in Tau Ceti: a common strengthening
of the two deciding conditions would have nonzero image below the
Boolean equality of two distinct check names, which is zero.

There is also an exact possible-value characterization:

    x ∈ V_i(p,q)  ⇔  e(p,q) ∧ ⟦t_i = check(c(x))⟧ ≠ 0.

The forward direction uses monotonicity and nonzero images. The
reverse direction uses CompletionMap.exists_le_apply_le_of_inf_ne_bot,
so there is no implicit assumption about forcing names being decided.

The membership value ⟦t∈check(X)⟧ is the supremum of its equalities
to the check names of the coded members (here check(X) is the actual
PSet.mk X c canonical name). Distributivity of finite meet over
arbitrary joins proves decision density below conditions forcing
membership in the coded ground set.

**Boolean Easton covering theorem.** Under the prefix/tail assumptions
and |I|≤μ for infinite μ, there exist q'≤q and one ground set S⊆X
with |S|≤μ such that for every i,

    e(p,q') ∧ ⟦t_i ∈ check(X)⟧ ≤ ⟦t_i ∈ check(S)⟧.

Take S to be the union of possible-value sets from product_range_bound.
For every x outside S the equality value of t_i with check(x) meets
e(p,q') in zero; the other terms are included in check(S).
Distribute the meet over the membership supremum.

In particular if e(p,q') forces each t_i to belong to check(X),
it forces each t_i to belong to the same small ground set check(S).
No global membership hypothesis is needed for the displayed
local implication. This is strictly more concrete than the abstract
decision-interface theorem: it uses actual Boolean-valued names,
canonical ground sets and Boolean membership.

Remaining gap: construct a formal interpretation of a name for an
arbitrary function as this ground-indexed family of names, prove
the relevant function/ordinal semantics, and connect to generic
extension truth or a Boolean model of the needed ZFC fragment.
This module does not assume or establish those facts. It therefore
does not certify full cardinal preservation or Erdős 1168.

Six additional axiom-audited candidates are in BooleanDecisions.lean.
Sources at the audited pinned snapshot:
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/BName/Check.lean
- https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-06/TauCeti/SetTheory/Forcing/RegularCompletion.lean
