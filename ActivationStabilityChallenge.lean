module

public import Mathlib.SetTheory.Cardinal.Regular

/-! Independent statements of the activation-stability obstruction. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.EHR
abbrev Vtx : Type := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
end Erdos1218.EHR

open Erdos1218.EHR
namespace Erdos1168.ActivationStability

theorem tail_common_row_of_stable
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hstable : ∀ n (x : X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → (x ∈ P β n ↔ x ∈ P t n)) :
    ∃ f : (∀ n, X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → ∀ n, f n ∈ P β n := by
  sorry

theorem tail_common_row_of_antitone
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hmono : ∀ n : ℕ, ∃ t : Vtx, ∀ β γ : Vtx,
      t ≤ β → β ≤ γ → P γ n ⊆ P β n) :
    ∃ f : (∀ n, X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → ∀ n, f n ∈ P β n := by
  sorry

theorem bad_selection_of_stable
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hstable : ∀ n (x : X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → (x ∈ P β n ↔ x ∈ P t n))
    (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x) :
    ∃ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) ∧
      ∃ Y : Set Vtx, #Y = ℵ_ (ω + 1) ∧
        ∀ n x, x ∈ Y → ∀ y, y ∈ Y → ¬ adj n (r x n) (r y n) := by
  sorry

end Erdos1168.ActivationStability
