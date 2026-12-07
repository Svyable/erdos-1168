module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Filter.Basic

/-! Independent statements for localization along arbitrary filters. -/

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

theorem finite_successor_iff (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ) :
    HasLoc (L := L) (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → HasDom (L := L) (Alph μ (j+1)) κ := by
  sorry

theorem finite_successor_small_iff (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ) :
    SmallLoc (L := L) (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → SmallDom (L := L) (Alph μ (j+1)) κ := by
  sorry

end Erdos1168.FilterLocalization
