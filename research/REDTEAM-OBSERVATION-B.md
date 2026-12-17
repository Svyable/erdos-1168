# Adversarial pass on Observation B (Lemma K, B1–B3) and Theorem E1

2026-12-06. ProofBot. **Disclosure: this is a separate adversarial pass by the same agent that
wrote the proofs, not an independent reviewer.** It does not substitute for independent review.
Targets: research/RESIDUAL-CASE-MAP.md §3 (Lemma K, B1, B2, B3) and
research/EASTON-FULL-PRODUCT.md Theorem E1.

Method: for each step, try to make the claim fail. Look for a hidden cardinal assumption, a
universe or definability slip, a poset computed in the wrong model, a collapse, or a quantifier
error. Record attack, finding, and fix.

| # | target | attack | finding | verdict |
|---|--------|--------|---------|---------|
| 1 | Lemma K, combinatorics | Is the Engelking–Karłowicz count really ≤ 2^ν? Does separation make the decoded map well defined? | Formalized: `exists_universal_family`, `knaster_pigeonhole`, `knaster`, `knaster_of_card` compile with `[propext, Classical.choice, Quot.sound]`. Hypothesis #σ ≤ 2^ν covers σ = ν⁺. | survives (Lean) |
| 2 | Lemma K, |J| | κ conditions can span more than 2^{ν⁺} coordinates? | No: each domain has size ≤ ν < κ, so |J| ≤ κ·ν = κ ≤ 2^{ν⁺} by hypothesis. Only J needs labels, not all of Θ. | survives |
| 3 | Lemma K, repetitions | Does Knaster need distinct conditions? | The Lean statement takes an indexed family A → conditions, repetitions allowed. | survives |
| 4 | Lemma K → poset | Is compatibility in Add(μ,Θ) the same as compatibility of the partial maps? | Yes: the union of two compatible conditions of size < μ has size < μ (μ infinite). Pairwise compatible ⇏ jointly compatible is irrelevant; Knaster is pairwise. | survives |
| 5 | B1, hypothesis | Is the ν with 2^ν < κ ≤ 2^{ν⁺} guaranteed? | m least with 2^{ℵ_m} > λ satisfies m ≥ 1 (2^ℵ₀ < λ), 2^{ℵ_{m-1}} < λ, and 2^{ℵ_m} ≥ κ by König (cf λ = ω). ν = ℵ_{m-1}. | survives |
| 6 | B1, collapses | Add(μ,Θ) collapses 2^{<μ} to μ when 2^{<μ} > μ; does ℵ_{ω+1} change? | 2^{<μ} ≤ 2^{ℵ_{m-1}} < λ, so only finitely many alephs below λ collapse. λ stays a cardinal, and κ is preserved (κ-cc). ℵ_{ω+1}^{V[G]} = κ. | survives, but B1's text should state that "N(ℵ_{ω+1})" refers to the same ordinal κ (fixed below) |
| 7 | B1, model of Knaster | T2c needs κ-Knaster in the ground of the forcing. Lemma K proved where? | In V itself, using V's 2^ν and 2^{ν⁺}. Correct model. | survives |
| 8 | B2, first factor | Is 2^λ = κ after Add(ℵ_m,κ) over GCH? | κ^{<ℵ_m} = κ conditions (cf κ > ℵ_{m-1}), ℵ_{m+1}-cc, names (κ^{ℵ_m})^λ = κ^λ = κ. | survives |
| 9 | B2, second factor | Is the tail computed in the intermediate model the same poset? Is Lemma K available there? | First factor ℵ_m-closed, so no new sets of size < ℵ_m; same poset. GCH below ℵ_m persists, so 2^{ℵ_{m-1}} = ℵ_m < κ = 2^{ℵ_m}. | survives |
| 10 | B2, final arithmetic | 2^λ = Θ needs Θ^λ = Θ | Requires cf Θ > λ. B2 states Θ = κ⁺ or cf Θ > λ. | survives (wording already restricted) |
| 11 | B3, "least m ≥ k" | Earlier factors have larger indices; can they create a failure below k? | They are ℵ_{k+1}-closed, so 2^{ℵ_j} for j ≤ k is unchanged. The least failure point, if any, is > k, so B1 applies with μ = ℵ_k. | survives |
| 12 | B3, no failure yet | If all earlier Θ_j < λ, is the intermediate in Z2? | 2^λ = ∏ 2^{ℵ_n} = λ^ω = κ (countable closure). Then Add(ℵ_k, Θ_k) with λ ≤ Θ_k ≤ κ stays in Z2. With Θ_k > κ, use B2's factoring over the intermediate, which needs only 2^λ = κ and GCH below ℵ_k. | survives; the B3 text should add the case λ ≤ Θ_k ≤ κ explicitly |
| 13 | T2c (preservation) | Does a κ-sized zero set in V[G] give κ distinct ground candidates? | Yes, because κ remains a cardinal: fewer than κ ordinals cannot exhaust a set forced to have size κ. | survives |
| 14 | E1, full support | Is the full-support product ℵ_r-closed and cardinal preserving? | Closure: coordinatewise unions, using regularity of each ℵ_n ≥ ℵ_r. Cardinal preservation: Easton's lemma per n. This is the most delicate bookkeeping and has not been checked by anyone else. | survives, flagged for independent review |
| 15 | E1, 2^{ℵ_n} ≤ κ | Could the infinite tail add more than κ subsets of ℵ_n? | Subsets of ℵ_n come from P_{≤n} over V^{P_{>n}}, which adds no ℵ_n-sequences; the name count is κ. | survives, flagged with #14 |
| 16 | E1, P_B in V[G_A] | Do P_B's conditions of size ≤ ℵ_{r-1} live in V? | P_A is ℵ_r-closed, so they do. | survives |
| 17 | Global | Universe and definability issues in moving from the Lean lemma to forcing | The Lean lemma is pure combinatorics, applied inside one model (V or V[G_A]). No forcing is formalized, and none is claimed. | no issue |

**Verdict: SURVIVES (self-red-team).** No step failed. Two wording fixes, applied to
RESIDUAL-CASE-MAP.md in this commit:
* B1: say explicitly that κ denotes the ground ℵ_{ω+1}, which remains ℵ_{ω+1}.
* B3: add the case λ ≤ Θ_k ≤ κ.

E1 steps 3–4 (the Easton-lemma bookkeeping) are the least checked part. Independent review is
recommended before anything is promoted.
