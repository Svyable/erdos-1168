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

end Erdos1168.Caliber
