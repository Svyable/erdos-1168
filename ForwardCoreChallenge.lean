module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statement surface for the hereditary forward-fiber core. -/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique
variable {V : Type} (c : Sym2 V → ℕ)
def ZeroOn (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = 0
end Erdos1168.RainbowClique

open Erdos1168.RainbowClique
namespace Erdos1168.ForwardCore

variable {V : Type} [LinearOrder V]

/-- Forward neighbors of a center in one positive color, inside A. -/
def ForwardFiber (c : Sym2 V → ℕ) (A : Set V) (x : V) (n : ℕ) : Set V :=
  {y | y ∈ A ∧ x < y ∧ c s(x,y) = n+1}

/-- All positive colors indexed below m are absent between distinct vertices. -/
def AvoidsPrefix (c : Sym2 V → ℕ) (A : Set V) (m : ℕ) : Prop :=
  ∀ n < m, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ n+1

/-- The vertices with arbitrarily late large forward color fibers in A. -/
def ForwardCore (μ : Cardinal.{0}) (c : Sym2 V → ℕ) (A : Set V) : Set V :=
  {x | x ∈ A ∧ ∀ m : ℕ, ∃ n ≥ m, μ < #(ForwardFiber c A x n)}


theorem large_subset_avoids_prefix (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (A : Set V) (hA : μ < #A) (m : ℕ) :
    ∃ B ⊆ A, μ < #B ∧ AvoidsPrefix c B m := by
  sorry

theorem large_forward_fiber_after_prefix (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A)
    (A : Set V) (hA : μ < #A) (m : ℕ) :
    ∃ x ∈ A, ∃ n ≥ m, μ < #(ForwardFiber c A x n) := by
  sorry

theorem forward_core_small_complement (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) :
    #(↥(A \ ForwardCore μ c A)) ≤ μ := by
  sorry

theorem forward_core_large (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) (hA : μ < #A) :
    μ < #(ForwardCore μ c A) := by
  sorry

theorem forward_core_idempotent (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) :
    ForwardCore μ c (ForwardCore μ c A) = ForwardCore μ c A := by
  sorry

end Erdos1168.ForwardCore
