# The full-support Easton product ∏_{1≤n<ω} Add(ℵ_n, Θ_n) over GCH

2026-12-06. AI-assisted research note (ProofBot). No solution of Erdős 1168, no priority claim.
Notation: λ = ℵ_ω, κ = λ⁺, N(κ) means κ ↛ (κ,(3)_ω)². Add(ℵ_n, X) is the poset of partial
functions X × ℵ_n → 2 of size < ℵ_n. P = ∏_{1≤n<ω} Add(ℵ_n, Θ_n) has full support. The ground
model V satisfies GCH. Status tags: **[proved]** an elementary argument written in full here;
**[written, unreviewed]** a proof that still needs an independent check; **[open]**.

**Outcome.** For the target Θ_n = ℵ_{ω+1+n}, N(κ) is **not decided**. Theorem E1 settles the
closest variant: only finitely many blocks exceed κ, and the full-support tail is arbitrary
below κ. §3 isolates why the method stops there.

## 1. What changes when the support is infinite

**E0 [proved].** If infinitely many Θ_n ≥ 1, then P has an antichain of size κ in V, so P is not κ-cc.

*Proof.* Under GCH, 2^{ℵ_{n-1}} = ℵ_n. So for n ≥ 2 there are ℵ_n pairwise incompatible conditions
of Add(ℵ_n, 1) with domain {0} × ℵ_{n-1}, say c_n(ξ) for ξ < ℵ_n. For f ∈ ∏_{n≥2} ℵ_n, let p_f(n) =
c_n(f(n)) on the nontrivial blocks (∅ elsewhere). Distinct f give incompatible p_f, and
|∏ ℵ_n| = ℵ_ω^{ℵ₀} = κ. ∎

So P cannot preserve a ground witness by a chain condition argument at the top level. E1 below
shows this is no obstruction by itself: its models also satisfy E0.

**E0′ [proved].** If Θ_1 ≥ κ, then ground-model stick families do not survive. Let g be the
generic function on {(α,0) : α < κ} ⊆ Θ_1 × ℵ_1 and A = {α : g(α,0) = 1}. Density gives |A| = κ.
For each uncountable ground S ⊆ κ, the conditions placing a 0 somewhere on S are dense (conditions
are countable). So A contains no uncountable ground set. Any stick family in V[G] would have to
be new.

## 2. The closest variant that we can settle

**Theorem E1 [written, unreviewed].** Assume GCH. Suppose only finitely many n have Θ_n > κ,
at least one does, and r is the largest such n. Then V^P ⊨ N(κ). Moreover V^P has 2^ℵ₀ = ℵ₁,
2^{ℵ_r} ≥ Θ_r > λ and 2^λ > κ, so it lies in the non-strong-limit residual region R_nsl. If no
Θ_n exceeds κ, then V^P ⊨ 2^λ = κ and N(κ) holds by Erdős–Hajnal–Rado.

*Proof.*
1. *Factor.* Choose A_r ⊆ Θ_r of size κ. Let
   P_A = Add(ℵ_r, A_r) × ∏_{n>r} Add(ℵ_n, Θ_n) (full support) and
   P_B = ∏_{n<r} Add(ℵ_n, Θ_n) × Add(ℵ_r, Θ_r ∖ A_r). Then P ≅ P_A × P_B.
2. *P_A is ℵ_r-closed.* Take coordinatewise unions of a descending sequence of length < ℵ_r. In
   block n ≥ r the union has size < ℵ_n, by regularity of ℵ_n. So V[G_A] has no new sequences of
   length < ℵ_r. In particular GCH holds below ℵ_r, 2^{ℵ_{r-1}} = ℵ_r, and (since r ≥ 1) there
   are no new ω-sequences, so λ^ω = κ^ω = κ is computed as in V.
3. *Cardinals are preserved.* For each n write P_A = P_{≤n} × P_{>n}. P_{>n} is ℵ_{n+1}-closed.
   P_{≤n} is a finite product of Add(ℵ_j, ≤κ) with j ≤ n, which under GCH is ℵ_{n+1}-Knaster.
   By Easton's lemma it is ℵ_{n+1}-cc over V^{P_{>n}}. This preserves every ℵ_n and the regularity
   of κ. |P_A| ≤ ∏_n κ^{<ℵ_n} = κ^ω = κ, so cardinals above κ are preserved too.
4. *2^λ = κ in V[G_A].* For n ≥ r, A_r already gives 2^{ℵ_n} ≥ 2^{ℵ_r} ≥ κ. For the upper bound,
   subsets of ℵ_n lie in V[G_{>n}][G_{≤n}], and V[G_{>n}] has the same P(ℵ_n) and the same
   ℵ_n-sequences as V. The nice P_{≤n}-names number at most (κ^{ℵ_n})^{ℵ_n} = κ there. Hence
   2^λ ≤ ∏_n 2^{ℵ_n} ≤ κ^ω = κ.
5. *Witness.* By Erdős–Hajnal–Rado (repository Lean: `not_cardinalCountableColorRamsey_of_power_eq`)
   there is a witness c to N(κ) in V[G_A].
6. *P_B is κ-Knaster in V[G_A].* By step 2, P_B^V = P_B^{V[G_A]}. View a condition of P_B as a
   partial binary map on the disjoint union I of its coordinate sets. Its size is ≤ ℵ_{r-1}, since it
   is a finite union of sets of size < ℵ_n ≤ ℵ_r. Two conditions are compatible iff these maps are
   compatible. Given κ conditions, their domains span J with |J| ≤ κ = 2^{ℵ_r}. Apply Lemma K with
   ν = ℵ_{r-1}: 2^ν = ℵ_r < κ and |J| ≤ 2^{ν⁺}. This is
   `Erdos1168.EngelkingKarlowicz.knaster_of_card` in Lean, with standard axioms.
7. *Preservation.* A κ-Knaster forcing preserves a ground witness on regular κ (PR #19 §2, T2c in
   PR19-LAMPORT-AUDIT.md). P_B preserves cardinals because GCH holds below ℵ_r in V[G_A] and its
   factors are Cohen at ℵ_n ≤ ℵ_r. So c witnesses N(ℵ_{ω+1}) in V[G] = V[G_A][G_B].
8. *Arithmetic of V^P.* Every factor is countably closed, so 2^ℵ₀ = ℵ₁. Θ_r Cohen subsets of ℵ_r
   give 2^{ℵ_r} ≥ Θ_r > κ, hence 2^λ > κ. ∎

E1 strictly extends Corollary B3, which covered finite products: E1 allows an infinite
full-support tail ∏_{n>r} Add(ℵ_n, Θ_n) with Θ_n ≤ κ. E1's final models satisfy E0 (they are not
κ-cc over V) and, if Θ_1 ≥ κ, E0′. So N(κ) can hold in R_nsl models where neither the chain
condition nor ground stick explains it.

## 3. Why the method stops at infinitely many big blocks

Assume Θ_n > κ for infinitely many n, as in the target Θ_n = ℵ_{ω+1+n}. Consider any
*coordinate factorization* P ≅ P_A × P_B, meaning P_A uses index sets A_n ⊆ Θ_n in each block,
and suppose V^{P_A} ⊨ 2^λ = κ, which is what EHR needs.

**E2 [proved].** Then |A_n| ≤ κ for every n, since |A_n| > κ would give 2^{ℵ_n} > κ. So P_B
contains a factor Add(ℵ_n, Θ_n ∖ A_n) of size > κ for infinitely many n. Lemma K needs a single
ν with 2^ν < κ ≤ 2^{ν⁺} that bounds the conditions considered. In V^{P_A}, ν is the cardinal
just below the first failure point m′ (the least m′ with 2^{ℵ_{m′}} > λ), so ν < λ. Blocks
with n > m′ have conditions of size ℵ_{m′} > ν. So Lemma K is inapplicable to infinitely many
factors of P_B. A single factor with n > m′ already falls outside it: the pigeonhole would need
fewer than κ total maps realizing all partial maps of size ℵ_{m′}, while 2^{ℵ_{m′}} = κ there.

**E3 [written, unreviewed; depends on PR #14 §3].** If V^{P_A} additionally makes λ a strong limit,
then P_B is not κ-Knaster in V^{P_A}. PR #14 §3 gives, under strong limit and 2^λ = κ, κ countable
partial binary maps on λ with no total map extending κ of them (W(λ)). Place their domains on λ
fresh coordinates of Θ_1 ∖ A_1 at level 0. V^{P_A} adds no countable sets, so these are
conditions of P_B's ℵ_1-block. A pairwise compatible κ-subfamily would have a union extendible to
a total map, a contradiction. This is why the descending-order argument (B3) needs a top factor.

**What remains open [open].** The coordinate-factorization plus Lemma K method cannot settle the
target. Settling it needs one of the following:
* an intermediate V^{P_A} with 2^λ = κ, necessarily non-strong-limit by E3, in which the remaining
  high blocks Add(ℵ_n, ·), n > m′, are κ-Knaster for a reason other than Engelking–Karłowicz;
* a direct witness in V^P built from the generic (e.g. a stick-type family or a GHS-type
  sequence; GHS lifting itself is excluded by Observation A);
* or a proof that every witness is destroyed. That would make V^P the first candidate model of the
  positive relation ℵ_{ω+1} → (ℵ_{ω+1},(3)_ω)². Nothing here suggests it, and E1 shows that a
  failure of κ-cc does not destroy witnesses.

The non-factorization intermediate models, such as quotients and non-product subforcings, are
not covered by E2/E3.

## 4. Next steps

1. Test the smallest open case: Θ_n = κ⁺ for all n ≥ 1 (infinitely many big blocks, constant
   value). Look for an intermediate model where blocks n > m′ are κ-Knaster by a Δ-system argument
   relative to V's conditions. In V[G_A] those conditions are ground objects, so standard Δ-system
   counting may use V's arithmetic λ^{ℵ_k} = κ.
2. Independently review E1 steps 3–4 (Easton-lemma bookkeeping for full-support products) and E3's
   dependence on PR #14 §3.

**Update (follow-up).** `IN-EXTENSION-WITNESSES.md` treats Θ_n = ℵ_{ω+2} for all n and leaves
it undecided. It contains:
* M0: the model's arithmetic.
* E2′: every coordinate remainder P_B fails κ-cc.
* O1–O3: three witness classes ruled out. They are method obstructions only.
* O4: a reduction to a tree problem at heights ω₂, ω₃, ….

The κ-Knaster preservation core is formalized in `Erdos1218/KnasterPreservation.lean`.
