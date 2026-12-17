module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statement surface. CardinalCountableColorRamsey is copied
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
namespace Erdos1168.ActivationBox

/-- A box whose coordinate sets are independent in the local graphs. -/
def IndependentBox (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (D : ∀ n, Set (X n)) : Prop :=
  ∀ n x, x ∈ D n → ∀ y, y ∈ D n → ¬ adj n x y

/-- Vertices at which an allowed row can be selected inside a given box. -/
def BadVertices (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (D : ∀ n, Set (X n)) : Set Vtx :=
  {β | ∀ n, ∃ x, x ∈ P β n ∧ x ∈ D n}

/-- Every independent box permits allowed selections at fewer than κ vertices. -/
def SmallBadBoxes (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (P : Vtx → ∀ n, Set (X n)) : Prop :=
  ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
    #(BadVertices X P D) < ℵ_ (ω + 1)

/-- Every row selection from the allowed sets has an edge on every full-sized set. -/
def EverySelectionWorks (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (P : Vtx → ∀ n, Set (X n)) : Prop :=
  ∀ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) →
    ∀ Y : Set Vtx, #Y = ℵ_ (ω + 1) →
      ∃ (n : ℕ) (x : Vtx), x ∈ Y ∧
        ∃ y ∈ Y, x ≠ y ∧ adj n (r x n) (r y n)


theorem every_selection_iff_small_bad_boxes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty) :
    EverySelectionWorks X adj P ↔ SmallBadBoxes X adj P := by
  sorry

theorem negative_of_small_bad_boxes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty)
    (hbox : SmallBadBoxes X adj P) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  sorry

theorem negative_of_tail_active_union
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (A : Type) (H : A → ∀ n, Set (X n))
    (active : Vtx → ℕ → Set A)
    (havoid : ∀ β n, ∃ x : X n, ∀ a ∈ active β n, x ∉ H a n)
    (hcover : ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
      ∃ t : Vtx, ∀ β : Vtx, t < β →
        ∃ n : ℕ, ∀ x ∈ D n, ∃ a ∈ active β n, x ∈ H a n) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  sorry

end Erdos1168.ActivationBox
