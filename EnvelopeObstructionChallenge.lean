module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statements of the noncofinal-envelope obstruction. -/

@[expose] public section

open Cardinal Ordinal Set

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


end Erdos1168.ActivationBox

open Erdos1168.ActivationBox
namespace Erdos1168.EnvelopeObstruction

theorem bad_selection_of_independent_hits
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty)
    (J : Set ℕ) (hJ : #(∀ j : J, X j.1) < ℵ_ (ω + 1))
    (D : ∀ n, Set (X n))
    (hD : ∀ n : ℕ, n ∉ J → ∀ x ∈ D n, ∀ y ∈ D n, ¬ adj n x y)
    (hhit : ∀ n : ℕ, n ∉ J → ∀ β : Vtx, ∃ x, x ∈ P β n ∧ x ∈ D n) :
    ∃ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) ∧
      ∃ Y : Set Vtx, #Y = ℵ_ (ω + 1) ∧
        ∀ n x, x ∈ Y → ∀ y, y ∈ Y → ¬ adj n (r x n) (r y n) := by
  sorry

theorem not_every_selection_of_noncofinal_envelopes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (U : Vtx → ∀ n, Set (X n)) (hproper : ∀ β n, ∃ x, x ∉ U β n)
    (J : Set ℕ) (hJ : #(∀ j : J, X j.1) < ℵ_ (ω + 1))
    (hfail : ∀ n : ℕ, n ∉ J → ∃ D : Set (X n),
      (∀ x ∈ D, ∀ y ∈ D, ¬ adj n x y) ∧ ∀ β : Vtx, ¬ D ⊆ U β n) :
    ¬ EverySelectionWorks X adj (fun β n => (U β n)ᶜ) := by
  sorry

end Erdos1168.EnvelopeObstruction
