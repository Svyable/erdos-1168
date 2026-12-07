module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statement surface. CardinalCountableColorRamsey copied
from Formal Conjectures, Apache-2.0, as attributed in FCDefs.lean. -/

@[expose] public section

open Cardinal Ordinal Set
universe u

def CardinalCountableColorRamsey (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧
      #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)


namespace Erdos1218.EHR
abbrev Vtx : Type := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
end Erdos1218.EHR

open Erdos1218.EHR
namespace Erdos1168.AlmostScheduledStick

theorem exists_disjoint_large_pieces {V : Type} (μ : Cardinal.{0})
    (hμ : ℵ₀ ≤ μ) (S : Set V) (hS : Order.succ μ < #S) :
    ∃ P : μ.ord.ToType → Set V,
      (∀ i, P i ⊆ S) ∧
      (∀ i, Order.succ μ < #(P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  sorry

theorem exists_piece_subset {V I : Type} (P : I → Set V) (X : Set V)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (S : Set V) (hsub : ∀ i, P i ⊆ S) (hsmall : #((S \ X) : Set V) < #I) :
    ∃ i, P i ⊆ X := by
  sorry

theorem negative_of_almost_guessing
    (F : Vtx → ℕ → Set (Set Vtx))
    (hsmall : ∀ β n, #(F β n) ≤ ℵ_ (n : Ordinal))
    (hlarge : ∀ β n (S : F β n), Order.succ (ℵ_ (n : Ordinal)) < #S.1)
    (hbelow : ∀ β n (S : F β n), S.1 ⊆ Iio β)
    (hguess : ∀ X : Set Vtx, #X = ℵ_ (ω + 1) →
      ∃ β ∈ X, ∃ n : ℕ, ∃ S : F β n, #((S.1 \ X) : Set Vtx) < ℵ_ (n : Ordinal)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  sorry

end Erdos1168.AlmostScheduledStick
