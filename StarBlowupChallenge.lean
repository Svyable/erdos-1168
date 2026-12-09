module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Sym.Sym2

/-! Independent statements of the block-expanded oriented rectangle theorem. -/

@[expose] public section

open Cardinal Set

namespace Erdos1168.StarBlowup

variable {V B : Type} [LinearOrder V]

/-- The strictly later neighbors of the center in one positive color. -/
def LaterStar (c : Sym2 V → ℕ) (x : V) (n : ℕ) : Set V :=
  {y | x < y ∧ c s(x,y) = n+1}

/-- One entire copy block. -/
def LeftBlock (B : Type) (x : V) : Set (V × B) :=
  {p | p.1 = x}

/-- Retain a forward star only if its right side is large. -/
noncomputable def RightBlock (B : Type) (μ : Cardinal.{0})
    (c : Sym2 V → ℕ) (x : V) (n : ℕ) : Set (V × B) := by
  classical
  exact if μ < #(LaterStar c x n) then {p | p.1 ∈ LaterStar c x n} else ∅

/-- Union of the rectangles in one layer, symmetrized. -/
def LayerEdge (μ : Cardinal.{0}) (c : Sym2 V → ℕ)
    (n : ℕ) (p q : V × B) : Prop :=
  ∃ x : V, (p ∈ LeftBlock B x ∧ q ∈ RightBlock B μ c x n) ∨
    (q ∈ LeftBlock B x ∧ p ∈ RightBlock B μ c x n)


theorem large_projection (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hB : #B ≤ μ) (A : Set (V × B)) (hA : μ < #A) :
    μ < #(Prod.fst '' A) := by
  sorry

theorem rectangle_sizes (μ : Cardinal.{0}) (hB : #B = μ) (b : B)
    (c : Sym2 V → ℕ) (x : V) (n : ℕ) :
    #(LeftBlock B x) = μ ∧
      (RightBlock B μ c x n = ∅ ∨ μ < #(RightBlock B μ c x n)) ∧
      (∀ p ∈ LeftBlock B x, ∀ q ∈ RightBlock B μ c x n, p.1 < q.1) := by
  sorry

theorem layer_edge_projects (μ : Cardinal.{0}) (c : Sym2 V → ℕ)
    (n : ℕ) (p q : V × B) (h : LayerEdge μ c n p q) :
    p.1 ≠ q.1 ∧ c s(p.1,q.1) = n+1 := by
  sorry

theorem layer_triangle_free (μ : Cardinal.{0}) (c : Sym2 V → ℕ)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (n : ℕ) (p q r : V × B)
    (hpq : LayerEdge μ c n p q) (hpr : LayerEdge μ c n p r)
    (hqr : LayerEdge μ c n q r) : False := by
  sorry

theorem rectangles_hit (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hB : #B ≤ μ) (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ)
    (hhit : ∀ A : Set V, μ < #A →
      ¬ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0))
    (A : Set (V × B)) (hA : μ < #A) :
    ∃ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, LayerEdge μ c n x y := by
  sorry

end Erdos1168.StarBlowup
