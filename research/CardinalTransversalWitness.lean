/-
Copyright 2026 Svyable contributors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import TransversalSharpness

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

noncomputable section
open Classical

universe u

abbrev Height (μ : Cardinal.{u}) := (Order.succ μ).ord.ToType

def block (μ : Cardinal.{u}) (i : Nat) : Set (Nat × Height μ) :=
  {x | x.1 = i}

theorem block_cardinal (μ : Cardinal.{u}) (i : Nat) :
    #(block μ i) = Order.succ μ := by
  let e : block μ i ≃ Height μ :=
    { toFun := fun x => x.1.2
      invFun := fun a => ⟨(i, a), rfl⟩
      left_inv := by
        rintro ⟨⟨j, a⟩, hj⟩
        change j = i at hj
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact (mk_congr e).trans (mk_ord_toType _)

theorem backward_cardinal (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ)
    {i j : Nat} (hij : i < j) (b : Height μ) :
    #({y : Nat × Height μ | y ∈ block μ i ∧ color y (j, b) = 0} : Set _) ≤ μ := by
  let e : ({y : Nat × Height μ | y ∈ block μ i ∧ color y (j, b) = 0} : Set _) ≃
      Set.Iic b :=
    { toFun := by
        rintro ⟨⟨k, a⟩, hk, hz⟩
        change k = i at hk
        subst k
        exact ⟨a, le_of_not_gt ((backward_zero_iff hij a b).mp hz)⟩
      invFun := fun a =>
        ⟨(i, a.1), rfl, (backward_zero_iff hij a.1 b).mpr (not_lt_of_ge a.2)⟩
      left_inv := by
        rintro ⟨⟨k, a⟩, hk, hz⟩
        change k = i at hk
        subst k
        rfl
      right_inv := fun _ => rfl }
  rw [mk_congr e]
  have hmk : #(Height μ) = Order.succ μ := mk_ord_toType _
  have hsmall := mk_Iic_lt b (by rw [hmk, type_toType])
    (show ℵ₀ ≤ #(Height μ) by rw [hmk]; exact hμ.trans (Order.le_succ _))
  rw [hmk] at hsmall
  exact Order.lt_succ_iff.mp hsmall

theorem no_cardinal_transversal (μ : Cardinal.{u}) :
    ¬ ∃ f : Nat → Nat × Height μ, (∀ i, f i ∈ block μ i) ∧
      ∀ i j, i < j → color (f i) (f j) ≠ 0 := by
  rintro ⟨f, hf, h⟩
  have heq (i : Nat) : f i = (i, (f i).2) :=
    Prod.ext (show (f i).1 = i from hf i) rfl
  apply no_positive_transversal (wellFounded_lt) (fun i => (f i).2)
  intro i j hij
  rw [← heq i, ← heq j]
  exact h i j hij

/-- Exact witness against the non-strict block-size version with `Sym2` colors. -/
theorem weakened_block_bound_false (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    ∃ (W : Nat → Set (Nat × Height μ)) (c : Sym2 (Nat × Height μ) → Nat),
      (∀ i, #(W i) = Order.succ μ) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i j, i < j → ∀ x ∈ W j,
        #({y : Nat × Height μ | y ∈ W i ∧ c s(y, x) = 0} : Set _) ≤ μ) ∧
      ¬ ∃ f : Nat → Nat × Height μ, (∀ i, f i ∈ W i) ∧
        ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  let c : Sym2 (Nat × Height μ) → Nat := Sym2.lift ⟨color, color_symm⟩
  have hc (x y : Nat × Height μ) : c s(x, y) = color x y := rfl
  refine ⟨block μ, c, block_cardinal μ, ?_, ?_, ?_⟩
  · intro i j h
    rw [Set.disjoint_left]
    intro x hi hj
    exact h ((show x.1 = i from hi).symm.trans (show x.1 = j from hj))
  · rintro i j hij ⟨k, b⟩ hk
    change k = j at hk
    subst k
    simpa only [hc] using backward_cardinal μ hμ hij b
  · simpa only [hc] using no_cardinal_transversal μ

end

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.block_cardinal
#print axioms Erdos1168.TransversalSharpness.backward_cardinal
#print axioms Erdos1168.TransversalSharpness.no_cardinal_transversal
#print axioms Erdos1168.TransversalSharpness.weakened_block_bound_false
