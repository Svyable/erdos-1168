# Erdős 1168: where the unconditional case actually lives

2026-12-06. AI-assisted research note (ProofBot). No solution of 1168 and no priority claim.
Notation: λ = ℵ_ω, κ = λ⁺ = ℵ_{ω+1}, N(κ) means κ ↛ (κ,(3)_ω)². Status tags:
**[Lean]** compiled in this repository's build with the listed axioms; **[paper, unreviewed]**
written proof awaiting independent review; **[cited]** a result of the cited source, checked
against the source text as noted.

## 1. Arithmetic map

| region | arithmetic | status of N(κ) | mechanism |
|--------|------------|----------------|-----------|
| Z1 | 2^ℵ₀ > λ (equivalently ≥ κ, since cf λ = ω) | holds in ZFC | first-difference colouring of κ distinct reals: three branches of the binary tree cannot split at one node, so no colour class has a triangle and colour 0 is unused [classical; GHS p. 2 "if one forces 2^{cf λ} ≥ λ⁺ then a negative result obtains"] |
| Z2 | 2^λ = κ | holds in ZFC | Erdős–Hajnal–Rado [GHS Thm 0.1; repo Lean `not_cardinalCountableColorRamsey_of_power_eq`] |
| R_sl | 2^ℵ₀ < λ, λ strong limit, 2^λ > κ (SCH fails at ℵ_ω) | **open**; N is consistent here (GHS §2, from large cardinals) | GHS Thm 2.2 (needs a filter-generic sequence, hypothesis (C)); stick; W(λ); repo criteria |
| R_nsl | 2^ℵ₀ < λ, λ not strong limit, 2^λ > κ | **open**; N holds in the Cohen models of §3 below | no general mechanism except stick-type guessing and the repo's equivalent reformulations (see §2) |

Since cf λ = ω, König gives 2^ℵ₀ ≠ λ, and in R_nsl the least m with 2^{ℵ_m} > λ satisfies
m ≥ 1, 2^{ℵ_m} ≥ κ, 2^{ℵ_{m-1}} < λ (as in CALIBER-AND-COHEN-PRESERVATION.md §2, PR #14).

**The unconditional case therefore needs exactly: 2^ℵ₀ < ℵ_ω and 2^{ℵ_ω} ≥ ℵ_{ω+2}.**
Everything outside that is settled by Z1/Z2. Inside it, the two sub-regions behave differently with
respect to every known mechanism:

| mechanism | R_sl | R_nsl |
|-----------|------|-------|
| EHR enumeration of [κ]^λ | unavailable (2^λ > κ) | unavailable |
| GHS Thm 1.1 / 2.2 (pcf lifting of local negative relations) | available modulo (C) | **provably inapplicable** (Obs. A) |
| signed families W(λ) = ¬Pr_{2,ℵ₁}(κ,λ) (Sh:620 6.12) | unknown | **fails** (PR #14 §2, Engelking–Karłowicz) |
| stick ϖ(λ) (GHS Thm 3.3), scheduled guessing (repo) | consistency unknown (GHS p. 20–22) | not excluded; unknown |
| catalogue / link / least-adjacency criteria | equivalent to N(κ) | equivalent to N(κ) |

## 2. Observation A: the GHS lifting theorem forces a strong limit [paper, unreviewed; elementary]

GHS Theorem 2.2 (arXiv:2502.16625v2, printed p. 10–11) assumes (A)(ℶ) λ = ⋃κ_i = ⋃λ_i and
(A)(ג) κ_i = cf κ_i < λ_i = cf λ_i with λ_i^{<κ_i} = λ_i. Their Claim 2.1, which supplies (B),
also assumes λ = λ^{<κ}.

*Claim.* If (A) holds at λ = ℵ_ω then λ is a strong limit.

*Proof.* Fix m. Since the κ_i are cofinal in λ, choose i with κ_i > ℵ_m. Then
λ_i = λ_i^{<κ_i} ≥ λ_i^{ℵ_m} ≥ 2^{ℵ_m}, so 2^{ℵ_m} ≤ λ_i < λ. ∎

GHS Theorem 1.1 assumes strong limit outright. So in R_nsl the only GHS route left is Theorem 3.3
(stick), which has no arithmetic hypothesis beyond cf λ < λ. GHS remark after Question 1.4 (p. 8):
a forcing for the positive relation "has to eliminate GCH at every unbounded sequence of cardinals
in λ whose true cofinality is λ⁺". In R_nsl every ℵ_n with n ≥ m already has 2^{ℵ_n} > λ, so this
necessary condition is met automatically there. GHS Question 1.4 asks for the positive relation only
with λ strong limit. **The non-strong-limit version is a separate target that needs no large cardinals
for its arithmetic.** Whether to pursue it as "the" independence target is a taste call for Sven.

## 3. Observation B: Cohen forcing at or below the failure point preserves N(κ) [paper, unreviewed]

*Lemma K.* Let ν be infinite with 2^ν < κ ≤ 2^{ν⁺}. For any set I and any regular μ ≤ ν⁺, the poset
Add(μ, I) of partial functions I×μ → 2 of size < μ is κ-Knaster; in fact any κ of its conditions
contain κ that are restrictions of a single total function.

*Proof.* Given κ conditions, their domains span J with |J| ≤ κ ≤ 2^{ν⁺}. By the
Engelking–Karłowicz construction written in PR #14 §2 (labels in 2^{ν⁺}; separate a domain of size ≤ ν
by ≤ ν coordinates; there are (ν⁺)^ν·2^ν = 2^ν codes), there are at most 2^ν < κ total maps on J
extending every partial map of size ≤ ν. Each condition has size ≤ ν. Pigeonhole with κ regular. ∎

*Corollary B1.* Suppose V ⊨ N(κ), 2^ℵ₀ < λ and λ is not a strong limit. Let m be least with
2^{ℵ_m} > λ and ν = ℵ_{m-1}. Then for every regular μ ≤ ℵ_m and every Θ,
V^{Add(μ,Θ)} ⊨ N(ℵ_{ω+1}).

Here κ is the ground ℵ_{ω+1}; it remains ℵ_{ω+1} in the extension.

*Proof.* Lemma K applies (Lean: `Erdos1168.EngelkingKarlowicz.knaster_of_card`). A κ-Knaster forcing preserves a ground witness (PR #19 §2, PR #14 §4.4,
audited in PR19-LAMPORT-AUDIT.md T2c). The forcing is κ-cc, so κ stays a cardinal. It may collapse
2^{<μ} to μ, finitely many alephs below λ, but ℵ_ω stays ℵ_ω and κ stays its successor. ∎

*Corollary B2 (generalizes the PR #14 model from m = 1 to every m ≥ 1).* Start from GCH and let
m ≥ 1, Θ = κ⁺ (or any Θ with cf Θ > λ). In V^{Add(ℵ_m,Θ)} we have 2^ℵ₀ < λ < 2^{ℵ_m} = 2^λ = Θ (an R_nsl model) and N(κ).

*Proof sketch.* Factor Add(ℵ_m,Θ) = Add(ℵ_m,κ) × Add(ℵ_m,Θ). Under GCH the first factor gives
2^{ℵ_m} = 2^λ = κ (nice-name count: κ^{ℵ_{m-1}} = κ conditions, ℵ_{m+1}-cc, κ^λ = κ), so EHR gives a
witness there. GCH below ℵ_m persists (ℵ_m-closed), so 2^{ℵ_{m-1}} = ℵ_m < κ = 2^{ℵ_m}. The second
factor is the same poset in the intermediate model (no new sequences of length < ℵ_m), and is
κ-Knaster by Lemma K with ν = ℵ_{m-1}. Cardinal arithmetic of the final model as in PR #14 §4.5 with
ω₁ replaced by ℵ_m. ∎

*Corollary B3 (finite Cohen patterns).* Over GCH, every finite product
Add(ℵ_{k_1},Θ_1) × ⋯ × Add(ℵ_{k_r},Θ_r) with 1 ≤ k_1 < ⋯ < k_r < ω satisfies N(κ).

*Proof sketch.* Force the factors in decreasing order of k. The top factor is handled by B2 (or by Z2
if cf Θ_r ≤ λ or Θ_r ≤ κ, after the usual count). Each later factor Add(ℵ_k,Θ) is computed the same
in the intermediate model, because the earlier factors are ℵ_{k+1}-closed. At that point the least m
with 2^{ℵ_m} > λ (if any) is at least k, so B1 applies with μ = ℵ_k. If no 2^{ℵ_m} exceeds λ yet, the
intermediate model is in Z2 (it satisfies GCH at λ), and the next factor either keeps 2^λ = κ
(Θ_k < λ, or λ ≤ Θ_k ≤ κ, which gives 2^{ℵ_k} = 2^λ = κ) or creates the failure point at k itself (Θ_k > κ); in the latter case use B2's factoring argument over that
intermediate model, which satisfies 2^λ = κ and GCH below ℵ_k (all that argument uses). Adding Add(ω,Θ) at any stage preserves N
(σ-centered, so σ-3-linked, so κ-Knaster). ∎

Consequence for independence attempts: in R_nsl, a model of the positive relation cannot be reached
from a model of N by adding Cohen subsets of any ℵ_k with k ≤ m (B1), by σ-3-linked forcing
(PR #19 §2), or by any κ-Knaster forcing. It must add bounded subsets of λ by a non-Knaster method,
or start from a ground model where N already fails.

What B does **not** cover: Add(ℵ_k, Θ) for k > m over an arbitrary N-model (conditions of size ≥ ℵ_m,
where 2^{ℵ_m} ≥ κ breaks the pigeonhole), and **full-support Easton products
∏_{n<ω} Add(ℵ_n, F(ℵ_n)) with infinitely many distinct values F(ℵ_n) > λ**. There the descending-order
argument of B3 has no top factor. These are the first concrete models in R_nsl where the truth of
N(κ) is not settled by any argument we know.

## 4. Observation C: the PR #19 link criterion is an exact reformulation [Lean]

`Erdos1218/LinkRefinement.lean`:

* `negative_of_link_colouring`: coarse relations `E n` with properly ℕ-coloured backward links and
  union meeting every κ-set give `¬ CardinalCountableColorRamsey κ`.
* `negative_iff_link_colouring`: the converse also holds (positive colour classes, constant colouring).

Axioms printed by `lake build` on this branch: `[propext, Classical.choice, Quot.sound]` for both
theorems (`no_triangle` uses only `[propext, Quot.sound]`). The full build of the repository
succeeded locally with Lean v4.35.0-rc2. CI on the PR is the authoritative check.

## 5. Tests against known consistency results

* **Easton-type models from GCH** with all values 2^{ℵ_n} < ℵ_ω: the standard computation gives
  2^{ℵ_ω} = ℵ_{ω+1} (not re-derived here), so they fall in Z2 and N holds. Easton patterns with
  finitely many Cohen blocks above the failure point fall under B3. Patterns with infinitely many
  distinct blocks are not covered (§3).
* **Gitik–Shelah, arXiv:math/9603206** (abstract checked): two models with GCH below ℵ_ω,
  2^{ℵ_ω} = ℵ_{ω+2}, and countable-box density d_{<ℵ₁}(ℵ_ω) = ℵ_{ω+1} in V₁, ℵ_{ω+2} in V₂. Density
  < κ would kill W(λ) by pigeonhole (Sh:620 6.4/6.9(2) is the Boolean-algebra analogue). Density = κ
  (V₁) or > κ (V₂) settles neither W(λ) nor N(κ) by any argument we have. **No counterexample and no
  new N-model is extracted from these; they are candidate test models for R_sl.**
* **GHS models** (strong/supercompact cardinals): N holds; R_sl.
* **Failure of SCH alone** does not give a counterexample: GHS show N is consistent with it.

No known consistency result yields a model of the positive relation ℵ_{ω+1} → (ℵ_{ω+1},(3)_ω)².

## 6. Best next steps

1. Decide N(κ) in the full-support Easton product ∏_{1≤n<ω} Add(ℵ_n, ℵ_{ω+1+n}) over GCH. This is
   the simplest R_nsl model not covered by B3. Either a witness survives (look for a κ-Knaster
   factorization along a pcf scale), or this is the first candidate model for the positive relation.
2. In R_sl, test whether GHS (C) or W(λ) holds in the Gitik–Shelah V₁ model.
3. Done: Lemma K is in `Erdos1218/EngelkingKarlowicz.lean`. The full-support Easton product is analysed in
   [EASTON-FULL-PRODUCT.md](EASTON-FULL-PRODUCT.md): its closest variant (finitely many big blocks) is settled
   by Theorem E1, and the obstruction for infinitely many big blocks is isolated. The adversarial pass is in
   [REDTEAM-OBSERVATION-B.md](REDTEAM-OBSERVATION-B.md).

## Sources checked for this note

* Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*, arXiv:2502.16625v2: Theorem 0.1,
  remark p. 2, Theorem 1.1, Question 1.4 and the following remark, Claim 2.1, Theorem 2.2,
  Definition 3.1, Theorem 3.3 (read from the arXiv PDF).
* Shelah, Sh:620, arXiv:math/9804156: 6.2–6.4, 6.9, 6.11–6.14 (read from the arXiv PDF).
* Gitik–Shelah, *On densities of box products*, arXiv:math/9603206: abstract and Theorem 1.1 statement.
* In-repo: CALIBER-AND-COHEN-PRESERVATION.md (PR #14), TRIANGLE-AMALGAMATION.md (PR #19).
