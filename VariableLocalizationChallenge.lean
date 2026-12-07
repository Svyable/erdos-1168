module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Filter.Basic

/-! Independent statement surface for variable-depth localization. -/

@[expose] public section

open Cardinal Ordinal Set Filter
universe u
namespace Erdos1168.FiniteLocalization
noncomputable def up (c : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => c
  | d + 1 => Order.succ (up c d)
end Erdos1168.FiniteLocalization

namespace Erdos1168.FilterLocalization
variable {I : Type u} (L : Filter I)

abbrev Alph (μ : I → Cardinal.{u}) (d : ℕ) (n : I) : Type u :=
  (Erdos1168.FiniteLocalization.up (μ n) d).ord.ToType

def EventualCover {X : I → Type u} {A : Type u}
    (F : A → ∀ n, Set (X n)) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n ∈ F a n

def HasLoc (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (F : A → ∀ n, Set (X n)), #A ≤ κ ∧
    (∀ a n, #(F a n) ≤ μ n) ∧ EventualCover (L := L) F

def HasDom (X : I → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ n, X n), #A ≤ κ ∧
    ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n < g a n

def SmallLoc (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ S : ∀ n, Set (X n), (∀ n, #(S n) ≤ μ n) ∧
      ∀ a : A, ∀ᶠ n in L, f a n ∈ S n

def SmallDom (X : I → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ g : ∀ n, X n, ∀ a : A, ∀ᶠ n in L, f a n < g n

end Erdos1168.FilterLocalization

open Erdos1168.FilterLocalization
namespace Erdos1168.VariableLocalization
variable {I : Type u} (L : Filter I)

/-- The ordinal representative of the finite successor of c at depth d. -/
abbrev Level (c : Cardinal.{u}) (d : ℕ) : Type u :=
  (Erdos1168.FiniteLocalization.up c d).ord.ToType

/-- A coordinate-dependent finite successor depth. -/
abbrev Profile (μ : I → Cardinal.{u}) (depth : I → ℕ) (i : I) : Type u :=
  Level (μ i) (depth i)

/-- At depth zero retain the entire alphabet; otherwise take an initial segment. -/
def Cap {c : Cardinal.{u}} {d : ℕ} (g : Level c d) : Set (Level c d) :=
  {x | d = 0 ∨ x < g}

/-- A family of top-layer bounds, imposing no constraint at depth zero. -/
def HasStepDom (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ i, Profile μ depth i), #A ≤ κ ∧
    ∀ f : (∀ i, Profile μ depth i), ∃ a : A, ∀ᶠ i in L, f i ∈ Cap (g a i)

/-- A common top-layer bound for every family of fewer than κ rows. -/
def SmallStepDom (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ i, Profile μ depth i,
    ∃ g : ∀ i, Profile μ depth i, ∀ a : A, ∀ᶠ i in L, f a i ∈ Cap (g i)


theorem variable_step_iff (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u})
    (hμ : ∀ i, ℵ₀ ≤ μ i) (hκ : ℵ₀ ≤ κ) :
    HasLoc (L := L) (Profile μ depth) μ κ ↔
      HasLoc (L := L) (Profile μ (fun i => (depth i).pred)) μ κ ∧
        HasStepDom (L := L) μ depth κ := by
  sorry

theorem variable_small_step_iff (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u})
    (hμ : ∀ i, ℵ₀ ≤ μ i) :
    SmallLoc (L := L) (Profile μ depth) μ κ ↔
      SmallLoc (L := L) (Profile μ (fun i => (depth i).pred)) μ κ ∧
        SmallStepDom (L := L) μ depth κ := by
  sorry

end Erdos1168.VariableLocalization
