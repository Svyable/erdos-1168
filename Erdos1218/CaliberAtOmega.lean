module

public import Erdos1218.Caliber

/-!
# Exact test for a small universal family at aleph omega

The diagonal assignment uses two different points of one block for each
natural number. Their membership patterns on the corresponding subfamily
of old assignments agree. Opposite signs exclude that entire subfamily.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.Caliber

abbrev OmegaLimit := (ℵ_ ω : Cardinal.{0})

private theorem block_embedding {I : Type} (hI : #I = OmegaLimit) :
    Nonempty ((ℕ × Slot) ↪ I) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_prod, mk_nat, mk_ord_toType, hI]
  exact (mul_le_mul' (aleph0_le_aleph ω) le_rfl).trans (mul_eq_self (aleph0_le_aleph ω)).le

/-- At a strong-limit aleph omega, every family of at most aleph omega
total assignments misses a single countable partial assignment. -/
theorem strong_limit_escape {I : Type} (hI : #I = OmegaLimit)
    (hlim : ∀ n : ℕ, (2 : Cardinal.{0}) ^ ℵ_ (n : Ordinal) < OmegaLimit)
    (F : Set (Set I)) (hF : #F ≤ OmegaLimit) : ¬ Universal ℵ₀ F := by
  classical
  obtain ⟨embed⟩ := block_embedding hI
  obtain ⟨idx⟩ := (Cardinal.le_def F Slot).mp (by simpa only [mk_ord_toType] using hF)
  let layer (n : ℕ) := {b : F // idx b < cut n}
  have hlayer (n : ℕ) : #(layer n) ≤ ℵ_ (n : Ordinal) := by
    rw [← mk_Iio_cut n]
    exact mk_le_of_injective (f := fun b : layer n =>
      (⟨idx b.1, b.2⟩ : Iio (cut n))) (fun b c he =>
        Subtype.ext (idx.injective (congrArg Subtype.val he)))
  let sig (n : ℕ) (x : Slot) : Set (layer n) := {b | embed (n, x) ∈ b.1.1}
  have pair (n : ℕ) : ∃ x y : Slot, x ≠ y ∧ sig n x = sig n y := by
    by_contra! hn
    have hinj : Function.Injective (sig n) := fun {x y} he => by
      by_contra hne
      exact hn x y hne he
    have hle := mk_le_of_injective hinj
    rw [mk_ord_toType, mk_set] at hle
    have hpow : (2 : Cardinal.{0}) ^ #(layer n) ≤ 2 ^ ℵ_ (n : Ordinal) := by
      exact two_pow_mono (hlayer n)
    exact (not_le_of_gt (hlim n)) (hle.trans hpow)
  choose x y hne heq using pair
  let pos (n : ℕ) := embed (n, x n)
  let neg (n : ℕ) := embed (n, y n)
  have hdis (n : ℕ) : neg n ∉ range pos := by
    rintro ⟨m, hm⟩
    have hxy : (m, x m) = (n, y n) := embed.injective hm
    have hmn : m = n := congrArg Prod.fst hxy
    subst m
    exact hne n (congrArg Prod.snd hxy)
  let D := range pos ∪ range neg
  have hD : #D ≤ ℵ₀ := by
    have hf : D.Countable := (countable_range pos).union (countable_range neg)
    letI : Countable D := hf
    first | exact mk_le_aleph0 D | exact mk_le_aleph0 | exact mk_le_aleph0_iff.mpr hf
  intro hall
  obtain ⟨B, hB, hh⟩ := hall D (range pos) hD
  let b : F := ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_lt_cut (idx b)
  have hp : pos n ∈ B := (hh _ (Or.inl (mem_range_self n))).2 (mem_range_self n)
  have he : pos n ∈ B ↔ neg n ∈ B := Set.ext_iff.mp (heq n) (⟨b, hn⟩ : layer n)
  exact hdis n ((hh _ (Or.inr (mem_range_self n))).1 (he.mp hp))

/-- Realizing all assignments on a single countably infinite support
already requires at least continuum many total assignments. -/
theorem continuum_le {I : Type} (e : ℕ ↪ I) {F : Set (Set I)}
    (hall : Universal ℵ₀ F) : (2 : Cardinal.{0}) ^ ℵ₀ ≤ #F := by
  classical
  let restrict (b : F) : Set ℕ := e ⁻¹' b.1
  have hs : Function.Surjective restrict := by
    intro s
    have hr : #(range e) ≤ ℵ₀ := by simpa only [mk_nat] using (mk_range_le (f := (e : ℕ → I)))
    obtain ⟨b, hb, hh⟩ := hall (range e) (e '' s) hr
    refine ⟨⟨b, hb⟩, ?_⟩
    ext n
    change e n ∈ b ↔ n ∈ s
    rw [hh _ (mem_range_self n)]
    exact ⟨fun ⟨m, hm, he⟩ => e.injective he ▸ hm, fun h => ⟨n, h, rfl⟩⟩
  simpa only [mk_set, mk_nat] using (mk_le_of_surjective hs)

/-- Complete arithmetic criterion, with no power-set hypothesis at aleph omega. -/
theorem omega_universal_iff {I : Type} (hI : #I = OmegaLimit) :
    (∃ F : Set (Set I), #F ≤ OmegaLimit ∧ Universal ℵ₀ F) ↔
      (2 : Cardinal.{0}) ^ ℵ₀ ≤ OmegaLimit ∧
      ∃ n : ℕ, OmegaLimit ≤ (2 : Cardinal.{0}) ^ ℵ_ (n : Ordinal) := by
  constructor
  · rintro ⟨F, hF, hall⟩
    obtain ⟨e⟩ := (Cardinal.le_def ℕ I).mp (by rw [mk_nat, hI]; exact aleph0_le_aleph ω)
    refine ⟨(continuum_le e hall).trans hF, ?_⟩
    by_contra! hn
    exact strong_limit_escape hI hn F hF hall
  · rintro ⟨hc, n, hn⟩
    have crossing (k : ℕ) (hk : OmegaLimit ≤ (2 : Cardinal.{0}) ^ ℵ_ (k : Ordinal)) :
        ∃ m : ℕ, (2 : Cardinal.{0}) ^ ℵ_ (m : Ordinal) ≤ OmegaLimit ∧
          OmegaLimit ≤ 2 ^ ((2 : Cardinal.{0}) ^ ℵ_ (m : Ordinal)) := by
      induction k with
      | zero =>
        refine ⟨0, by simpa using hc, hk.trans (Cardinal.cantor _).le⟩
      | succ k ih =>
        by_cases hprev : OmegaLimit ≤ (2 : Cardinal.{0}) ^ ℵ_ (k : Ordinal)
        · exact ih hprev
        · refine ⟨k, (lt_of_not_ge hprev).le, hk.trans ?_⟩
          have hstep : ℵ_ ((k + 1 : ℕ) : Ordinal) ≤ (2 : Cardinal.{0}) ^ ℵ_ (k : Ordinal) := by
            rw [Nat.cast_add_one, ← succ_aleph]
            exact Order.succ_le_of_lt (Cardinal.cantor _)
          exact two_pow_mono hstep
    obtain ⟨m, hm, hcap⟩ := crossing n hn
    let J := (ℵ_ (m : Ordinal) : Cardinal.{0}).ord.ToType
    have hJ : #J = ℵ_ (m : Ordinal) := mk_ord_toType _
    have hj : ℵ₀ ≤ #J := by rw [hJ]; exact aleph0_le_aleph _
    obtain ⟨F, hF, h⟩ := universal_extensions (I := I) (J := J) hj
      (by rw [hI, hJ]; exact hcap)
    refine ⟨F, hF.trans (by rw [hJ]; exact hm), ?_⟩
    intro D A hD
    exact h D A (hD.trans hj)

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.strong_limit_escape
#print axioms Erdos1168.Caliber.omega_universal_iff
