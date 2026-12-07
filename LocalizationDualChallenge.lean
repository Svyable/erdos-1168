module

public import Mathlib.SetTheory.Cardinal.Regular

/-! Independent statement of the dual finite-successor localization criterion.
The only deliberate hole is the selected theorem. Definitions are compared. -/

@[expose] public section

open Cardinal Ordinal Set
universe u
namespace Erdos1168.FiniteLocalization

noncomputable def up (c : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => c
  | d + 1 => Order.succ (up c d)

abbrev Alph (μ : ℕ → Cardinal.{u}) (d : ℕ) (n : ℕ) : Type u :=
  (up (μ n) d).ord.ToType

/-- Every family of fewer than κ rows is eventually captured by one
width-μ slalom; the finite exception may depend on the row. -/
def SmallLoc (X : ℕ → Type u) (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ S : ∀ n, Set (X n), (∀ n, #(S n) ≤ μ n) ∧
      ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, f a n ∈ S n

/-- Every family of fewer than κ rows has a common eventual strict
upper bound; the finite exception may depend on the row. -/
def SmallDom (X : ℕ → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ g : ∀ n, X n, ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, f a n < g n


theorem finite_successor_small_iff (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ) :
    SmallLoc (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → SmallDom (Alph μ (j+1)) κ := by
  sorry

end Erdos1168.FiniteLocalization
