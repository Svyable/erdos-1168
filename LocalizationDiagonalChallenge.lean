module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Filter.Basic

/-! Independent scheduled diagonal obstruction. -/

@[expose] public section

open Cardinal Ordinal Set Filter
universe u

namespace Erdos1168.FilterLocalization
variable {I : Type u} (L : Filter I)

def EventualCover {X : I → Type u} {A : Type u}
    (F : A → ∀ n, Set (X n)) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n ∈ F a n

def HasLoc (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (F : A → ∀ n, Set (X n)), #A ≤ κ ∧
    (∀ a n, #(F a n) ≤ μ n) ∧ EventualCover (L := L) F

def HasDom (X : I → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ n, X n), #A ≤ κ ∧
    ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n < g a n


end Erdos1168.FilterLocalization

open Erdos1168.FilterLocalization
namespace Erdos1168.LocalizationDiagonal
variable {I : Type u} (L : Filter I)

/-- A schedule of indices with eventually active labels and pointwise
capacity smaller than the corresponding coordinate alphabet. -/
def DiagonalSchedule (X : I → Type u) (μ : I → Cardinal.{u})
    (K : Type u) (E : I → Set K) : Prop :=
  (∀ i, #(E i) * μ i < #(X i)) ∧
    ∀ k : K, ∀ᶠ i in L, k ∈ E i


theorem scheduled_avoidance (X : I → Type u) (μ : I → Cardinal.{u})
    (K : Type u) (E : I → Set K) (hE : DiagonalSchedule (L := L) X μ K E)
    (A : Type u) (e : A ↪ K) (S : A → ∀ i, Set (X i))
    (hS : ∀ a i, #(S a i) ≤ μ i) :
    ∃ f : ∀ i, X i, ∀ a : A, ∀ᶠ i in L, f i ∉ S a i := by
  sorry

theorem not_hasLoc_of_schedule [NeBot L]
    (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (K : Type u) (hK : κ ≤ #K) (E : I → Set K)
    (hE : DiagonalSchedule (L := L) X μ K E) :
    ¬ HasLoc (L := L) X μ κ := by
  sorry

theorem not_hasDom_of_schedule [NeBot L]
    (X : I → Type u) [∀ i, Preorder (X i)] (μ : I → Cardinal.{u})
    (κ : Cardinal.{u}) (K : Type u) (hK : κ ≤ #K)
    (E : I → Set K) (hE : DiagonalSchedule (L := L) X μ K E)
    (hcap : ∀ i (x : X i), #(Iio x) ≤ μ i) :
    ¬ HasDom (L := L) X κ := by
  sorry

end Erdos1168.LocalizationDiagonal
