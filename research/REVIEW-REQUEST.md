# Request for independent review (Erdős 1168, PR #20)

2026-12-06. Prepared by ProofBot (AI-assisted). Each item below has been checked only by the agent
that wrote it, including a disclosed self-red-team (`REDTEAM-OBSERVATION-B.md`). None has been
checked by a human set theorist. Nothing here claims a solution of Erdős 1168.

Notation: λ = ℵ_ω, κ = ℵ_{ω+1}, N(κ) is κ ↛ (κ,(3)_ω)². Add(μ, X) is the poset of partial
functions X × μ → 2 of size < μ. "Full support" means the product of countably many posets with
all coordinates allowed nontrivial.

External results used throughout:
* Erdős–Hajnal–Rado (EHR): 2^λ = κ ⇒ N(κ). Repository Lean: `not_cardinalCountableColorRamsey_of_GCH`
  and `not_cardinalCountableColorRamsey_of_power_eq` (`Erdos1218/EHR1168.lean`).
* Jech, *Set Theory* (3rd millennium ed., Springer 2003):
  * Lemma 15.19 (p. 234): if P is λ-closed and Q is λ⁺-cc, then every function λ → M in M[G × H]
    lies in M[H];
  * Theorem 15.18 (Easton) and the proof that follows it.
* The Δ-system lemma and nice-name counting, as in Jech Ch. 9 and Ch. 14. Exact item numbers have
  not been rechecked; the reviewer should use their own reference.

---

## R1. M0 — the arithmetic of the full-support Easton model

**Where:** `research/IN-EXTENSION-WITNESSES.md` §0.

**Statement.** Assume V ⊨ GCH and P = ∏_{1≤n<ω} Add(ℵ_n, ℵ_{ω+2}) with full support. Then V^P has:
* (a) all cardinals and cofinalities preserved;
* (b) 2^ℵ₀ = ℵ₁;
* (c) 2^{ℵ_n} = ℵ_{ω+2} for 1 ≤ n < ω;
* (d) 2^λ = ℵ_{ω+2}.

**Steps to check.**
1. *Preservation of ℵ_n and of cofinalities ≤ λ.* The argument factors P = P_{≤n} × P_{>n}. Here
   P_{>n} is ℵ_{n+1}-closed and P_{≤n} is ℵ_{n+1}-cc in V. It then applies Jech Lemma 15.19 with
   λ := ℵ_n, so a cofinal map ℵ_n → κ in V^P lies in V^{P_{≤n}}, which is impossible by the
   chain condition.
   * Check that the "Easton's lemma" phrasing in the note matches Lemma 15.19 as used.
   * Check that cf^{V^P}(κ) ≥ ℵ_ω implies κ stays a regular cardinal.
2. *The Δ-system lemma for ℵ_{ω+2} supports of size ≤ ℵ_ω.* This needs
   ℵ_{ω+1}^{ℵ_ω} = ℵ_{ω+1} under GCH. Together with ≤ ℵ_{ω+1} patterns on a root, it gives
   ℵ_{ω+2}-Knaster.
3. *Upper bounds.* |P| = ℵ_{ω+2}^{ℵ₀} = ℵ_{ω+2}, and the nice-name count
   2^λ ≤ (ℵ_{ω+2}^{ℵ_{ω+1}})^{ℵ_ω} = ℵ_{ω+2}.
4. *No new reals.* A full-support product of countably closed posets is countably closed.

**Used by:** O2, G1 (`GENERIC-TREE-OMEGA2.md` §2), and E2′.

## R2. O2 — stick fails in V^P

**Where:** `research/IN-EXTENSION-WITNESSES.md` §2.

**Statement.** In V^P as in R1, for every family F of at most κ uncountable subsets of κ there is
X ⊆ κ with |X| = κ containing no member of F. In particular `Stick1168` (`Erdos1218/Stick.lean`)
fails in V^P.

**Steps to check.**
1. *Support count.* A nice name for F, as a subset of κ × κ, mentions at most κ coordinates in each
   block. This uses ℵ_{ω+2}-cc from R1 and supports of size ≤ ℵ_ω. So F ∈ V[G_A] for a coordinate
   sub-product P_A with index sets of size ≤ κ.
2. *Product lemma.* G_B is P_B-generic over V[G_A], where P_B is the complementary sub-product,
   computed in V.
3. *Density.* For S ∈ V[G_A] uncountable, the conditions putting a 0 at (ζ_α, 0) for some α ∈ S
   are dense in P_B. This holds because block-1 conditions are countable. The note also claims
   |X| = κ by density.

**Depends on:** R1 (ℵ_{ω+2}-cc and preservation of κ).

## R3. Theorem E1, steps 3–4

**Where:** `research/EASTON-FULL-PRODUCT.md` §2, Theorem E1, proof steps 3 and 4. Steps 1–2 and 5–8
depend on these.

**Setting.** V ⊨ GCH. Only finitely many n have Θ_n > κ, and r is the largest such n. Fix
A_r ⊆ Θ_r with |A_r| = κ and let P_A = Add(ℵ_r, A_r) × ∏_{n>r} Add(ℵ_n, Θ_n), with full
support and Θ_n ≤ κ for n > r.

**Step 3 (statement).** P_A preserves all cardinals and the regularity of κ, and |P_A| ≤ κ. The
argument is the same factorization as R1 step 1: P_{≤n} is a finite product of Add(ℵ_j, ≤ κ),
which is ℵ_{n+1}-Knaster under GCH, and P_{>n} is ℵ_{n+1}-closed. The bound comes from
|P_A| ≤ ∏_n κ^{<ℵ_n} = κ^ω = κ.
* *Check.* The note derives preservation of κ's regularity from the Easton factorization. The
  argument actually needed is the cofinality argument of R1 step 1 (cf ≥ ℵ_ω ⇒ regular). Please
  confirm that it applies verbatim.

**Step 4 (statement).** V^{P_A} ⊨ 2^λ = κ.
* *Lower bound.* A_r gives 2^{ℵ_r} ≥ κ.
* *Upper bound.* Every subset of ℵ_n lies in V[G_{>n}][G_{≤n}], and V[G_{>n}] has the same
  P(ℵ_n) and the same ℵ_n-sequences as V. There are at most κ nice P_{≤n}-names. Hence
  2^λ ≤ ∏_n 2^{ℵ_n} ≤ κ^ω = κ.
* *Check.* The application of Jech Lemma 15.19 here, and the claim κ^{ℵ_n} = κ under GCH (true,
  since cf κ > ℵ_n).

**Also please check step 6** (the Lemma K application) if time permits. Its combinatorial core is
Lean-checked (`knaster_of_card`). What is not checked is the claim that conditions of the
remaining factor P_B are partial binary maps of size ≤ ℵ_{r-1} on an index set of size ≤ κ,
computed the same in V[G_A].

## R4. Observation B — Lemma K and Corollaries B1–B3

**Where:** `research/RESIDUAL-CASE-MAP.md` §3. Adversarial notes are in `research/REDTEAM-OBSERVATION-B.md`.

**Lemma K (statement).** Let ν be infinite with 2^ν < κ ≤ 2^{ν⁺}. For any set I and any regular
μ ≤ ν⁺, Add(μ, I) is κ-Knaster. In fact any κ of its conditions contain κ that are restrictions
of a single total function.
* *Machine-checked core.* `Erdos1168.EngelkingKarlowicz.knaster_of_card` in
  `Erdos1218/EngelkingKarlowicz.lean` (axioms `[propext, Classical.choice, Quot.sound]`). It says:
  given κ partial binary maps with domains of size ≤ ν on an index set of size ≤ 2^{ν⁺}, κ of them
  are pairwise compatible.
* *To check by hand.* The κ conditions span an index set J with |J| ≤ κ ≤ 2^{ν⁺}, and conditions
  of Add(μ, I) with μ ≤ ν⁺ have size ≤ ν.

**Preservation step.** "A κ-Knaster forcing preserves a ground witness to N(κ)" (PR #19 §2,
audited as T2c in `research/PR19-LAMPORT-AUDIT.md`).
* *Machine-checked core.* `Erdos1168.KnasterPreservation.no_large_forced_family`
  (`Erdos1218/KnasterPreservation.lean`), with an abstract forcing relation.
* *To check by hand.* The forcing step: from a name for a κ-sized 0-homogeneous set, choose κ
  decided elements with conditions. This uses regularity and preservation of κ.

**Corollary B1 (statement).** Suppose V ⊨ N(κ), 2^ℵ₀ < λ, λ is not a strong limit, m is least
with 2^{ℵ_m} > λ, and ν = ℵ_{m-1}. Then V^{Add(μ,Θ)} ⊨ N(ℵ_{ω+1}) for every regular μ ≤ ℵ_m and
every Θ.
* *Check.* The cardinal bookkeeping: κ stays ℵ_{ω+1} even though Add(μ, Θ) may collapse 2^{<μ}.

**Corollary B2 (statement).** Over GCH with m ≥ 1 and cf Θ > λ, V^{Add(ℵ_m,Θ)} satisfies
2^ℵ₀ < λ < 2^{ℵ_m} = 2^λ = Θ and N(κ).
* *Check.* The factorization Add(ℵ_m, κ) × Add(ℵ_m, Θ), the nice-name count 2^λ = κ in the first
  factor, and the claim that the second factor is computed the same in the intermediate model.
  The final arithmetic is referred to PR #14 §4.5 with ω₁ replaced by ℵ_m.

**Corollary B3 (statement).** Over GCH, every finite product Add(ℵ_{k_1},Θ_1) × ⋯ × Add(ℵ_{k_r},Θ_r)
with 1 ≤ k_1 < ⋯ < k_r < ω satisfies N(κ).
* *Check.* The induction in decreasing k, including the case split for when the failure point
  m appears, as written in the proof sketch. This is a sketch, not a full proof.

---

### Not on this list, but written this round and also unreviewed

* G1, O5, O6, Claim R and R-limit in `research/GENERIC-TREE-OMEGA2.md`. G1 depends on R1.
* O3/O3′ are Lean-checked (`Erdos1218/FirstDifference.lean`).

### How to respond

Comment on PR #20 (https://github.com/Svyable/erdos-1168/pull/20) with the item number (R1–R4) and
the step. Any error should be recorded in the gap register of the relevant note before further work
builds on it.
