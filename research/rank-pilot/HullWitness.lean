module

public import Erdos1218.CountableHull

public section

open Cardinal Set

namespace Erdos1168.Caliber

/-- Uniformly shrinking witnesses for countable-pattern closure is equivalent to
having a small cofinal collection of countable tests, ordered by inclusion. -/
theorem small_hull_witnesses_iff_cofinal_tests (I : Type) (κ : Cardinal.{0}) :
    (∀ (H : Set (Set I)) (B : Set I), Approximates H B →
      ∃ T ⊆ H, #T ≤ κ ∧ Approximates T B) ↔
    ∃ K : Set (Set I), #K ≤ κ ∧ (∀ D ∈ K, #D ≤ ℵ₀) ∧
      ∀ D : Set I, #D ≤ ℵ₀ → ∃ E ∈ K, D ⊆ E := by
  classical
  constructor
  · intro h
    let H : Set (Set I) := {D | #D ≤ ℵ₀}
    have hall : Approximates H univ := fun D hd =>
      ⟨D, hd, fun x hx => iff_of_true hx (mem_univ x)⟩
    obtain ⟨T, hT, ht, ha⟩ := h H univ hall
    refine ⟨T, ht, fun D hD => hT hD, ?_⟩
    intro D hd
    obtain ⟨E, he, hag⟩ := ha D hd
    exact ⟨E, he, fun x hx => (hag x hx).2 (mem_univ x)⟩
  · rintro ⟨K, hk, hc, hcof⟩ H B hB
    have hw (D : K) := hB D.1 (hc D.1 D.2)
    choose f hf ha using hw
    refine ⟨range f, ?_, mk_range_le.trans hk, ?_⟩
    · rintro _ ⟨D, rfl⟩
      exact hf D
    · intro D hd
      obtain ⟨E, he, hDE⟩ := hcof D hd
      exact ⟨f ⟨E, he⟩, mem_range_self _, fun x hx => ha ⟨E, he⟩ x (hDE hx)⟩

open Ordinal Erdos1218.EHR

/-- At strong-limit aleph omega, countable tests have cofinality equal to the
whole power set. Encode every assignment by its restrictions below the cuts. -/
theorem power_le_of_cofinal_countable_tests
    (hsl : ∀ μ : Cardinal.{0}, μ < OmegaLimit → (2 : Cardinal.{0}) ^ μ < OmegaLimit)
    (K : Set (Set Slot)) (hc : ∀ D ∈ K, #D ≤ ℵ₀)
    (hcof : ∀ D : Set Slot, #D ≤ ℵ₀ → ∃ E ∈ K, D ⊆ E) :
    (2 : Cardinal.{0}) ^ OmegaLimit ≤ #K := by
  classical
  have enc (n : ℕ) : Nonempty (Set (Iio (cut n)) ↪ Slot) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_set, mk_Iio_cut, mk_ord_toType]
    exact (hsl _ (aleph_lt_aleph.mpr (natCast_lt_omega0 n))).le
  let code (B : Set Slot) (n : ℕ) := (enc n).some (Subtype.val ⁻¹' B)
  have inj : Function.Injective code := by
    intro A B h
    ext x
    obtain ⟨n, hn⟩ := exists_lt_cut x
    exact Set.ext_iff.mp ((enc n).some.injective (congrFun h n)) ⟨x, hn⟩
  let piece (E : K) := {B : Set Slot | ∀ n, code B n ∈ E.1}
  have hp (E : K) : #(piece E) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    let f (B : piece E) (n : ℕ) : E.1 := ⟨code B.1 n, B.2 n⟩
    have hfi : Function.Injective f := by
      intro A B h
      exact Subtype.ext (inj (funext fun n => congrArg Subtype.val (congrFun h n)))
    have hle := mk_le_of_injective hfi
    simp only [mk_arrow, mk_nat, Cardinal.lift_id] at hle
    have he : #E.1 ≤ (2 : Cardinal.{0}) ^ ℵ₀ :=
      (hc E.1 E.2).trans (Cardinal.cantor _).le
    exact hle.trans (by
      calc
        #E.1 ^ ℵ₀ ≤ ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ := by gcongr
        _ = 2 ^ ℵ₀ := by rw [← power_mul, mul_eq_self le_rfl])
  have hall : (⋃ E, piece E) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro B
    obtain ⟨E, he, hh⟩ := hcof (range (code B)) (mk_range_le.trans (mk_nat.le))
    exact mem_iUnion.mpr ⟨⟨E, he⟩, fun n => hh (mem_range_self n)⟩
  have bound := mk_iUnion_le_mul piece hp
  rw [hall, mk_univ, mk_set, mk_ord_toType] at bound
  by_contra! hsmall
  let θ := max (#K) ((2 : Cardinal.{0}) ^ ℵ₀)
  have hcsmall : (2 : Cardinal.{0}) ^ ℵ₀ < OmegaLimit := by
    apply hsl
    simpa using (aleph_lt_aleph.mpr (natCast_lt_omega0 0) :
      ℵ_ ((0 : ℕ) : Ordinal) < OmegaLimit)
  have hinf : ℵ₀ ≤ θ := (Cardinal.cantor ℵ₀).le.trans (le_max_right _ _)
  have hlt : θ < (2 : Cardinal.{0}) ^ OmegaLimit :=
    max_lt_iff.mpr ⟨hsmall, hcsmall.trans (Cardinal.cantor _)⟩
  exact hlt.not_ge (bound.trans ((mul_le_mul' (le_max_left _ _) (le_max_right _ _)).trans
    (mul_eq_self hinf).le))

/-- Exact uniform witness threshold on the singular alphabet in the problem. -/
theorem small_hull_witnesses_omega_iff_power
    (hsl : ∀ μ : Cardinal.{0}, μ < OmegaLimit → (2 : Cardinal.{0}) ^ μ < OmegaLimit)
    (κ : Cardinal.{0}) :
    (∀ (H : Set (Set Slot)) (B : Set Slot), Approximates H B →
      ∃ T ⊆ H, #T ≤ κ ∧ Approximates T B) ↔ (2 : Cardinal.{0}) ^ OmegaLimit ≤ κ := by
  constructor
  · intro h
    obtain ⟨K, hk, hc, hcof⟩ := (small_hull_witnesses_iff_cofinal_tests Slot κ).1 h
    exact (power_le_of_cofinal_countable_tests hsl K hc hcof).trans hk
  · intro hk H B h
    refine ⟨H, Subset.rfl, ?_, h⟩
    have hh := mk_le_mk_of_subset (subset_univ H)
    rw [mk_univ, mk_set, mk_ord_toType] at hh
    exact hh.trans hk

end Erdos1168.Caliber
