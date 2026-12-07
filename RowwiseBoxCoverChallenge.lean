module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statement. CardinalCountableColorRamsey is reproduced
from Formal Conjectures (Apache-2.0), as attributed in FCDefs.lean. -/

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


namespace Erdos1168.RowwiseBoxCover

/-- Independent coordinate box for an arbitrary family of local graphs. -/
def IndependentBox (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (D : ∀ n, Set (X n)) : Prop :=
  ∀ n x, x ∈ D n → ∀ y, y ∈ D n → ¬ adj n x y

/-- A proposed envelope is hit at arbitrarily late coordinates. -/
def WeakHit {X : ℕ → Type} (H : ∀ n, Set (X n)) (f : ∀ n, X n) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ f n ∈ H n


theorem negative_of_rowwise_box_cover (X : ℕ → Type)
    (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (A : Type) (H : A → ∀ n, Set (X n)) (hA : #A ≤ ℵ_ (ω + 1))
    (havoid : ∀ (n : ℕ) (B : Set A), #B ≤ ℵ_ (n : Ordinal) →
      ∃ x : X n, ∀ a ∈ B, x ∉ H a n)
    (hcover : ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
      ∃ B : Set A, #B ≤ ℵ_ ω ∧
        ∀ f : (∀ n, X n), (∀ n, f n ∈ D n) →
          ∃ a ∈ B, WeakHit (H a) f) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  sorry

end Erdos1168.RowwiseBoxCover
