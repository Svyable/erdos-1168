/-
Copyright 2026 Svyable contributors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Lean

/-! A counterexample to shrinking the blocks in a countable positive-transversal argument.
The ordinal/cardinal specialization is explained in the accompanying note. -/

@[expose] public section

namespace Erdos1168.TransversalSharpness

variable {A : Type u} [LT A] [DecidableRel ((· < ·) : A → A → Prop)]

/-- Between blocks i < j, put color i+1 exactly when the height drops. -/
def color (x y : Nat × A) : Nat :=
  if x.1 < y.1 ∧ y.2 < x.2 then x.1 + 1
  else if y.1 < x.1 ∧ x.2 < y.2 then y.1 + 1
  else 0

theorem color_symm (x y : Nat × A) : color x y = color y x := by
  by_cases h : x.1 < y.1 ∧ y.2 < x.2
  · have h' : ¬ (y.1 < x.1 ∧ x.2 < y.2) := fun hs => Nat.lt_asymm h.1 hs.1
    simp [color, h, h']
  · by_cases h' : y.1 < x.1 ∧ x.2 < y.2 <;> simp [color, h, h']

theorem color_of_lt {i j : Nat} (h : i < j) (a b : A) :
    color (i, a) (j, b) = if b < a then i + 1 else 0 := by
  simp [color, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem backward_zero_iff {i j : Nat} (h : i < j) (a b : A) :
    color (i, a) (j, b) = 0 ↔ ¬ b < a := by
  rw [color_of_lt h]
  by_cases hh : b < a <;> simp [hh]

theorem no_positive_triangle {i j k : Nat} (hij : i < j) (hjk : j < k)
    (a b c : A) {n : Nat} (hn : n ≠ 0)
    (hab : color (i, a) (j, b) = n) (hbc : color (j, b) (k, c) = n) : False := by
  rw [color_of_lt hij] at hab
  rw [color_of_lt hjk] at hbc
  split at hab <;> split at hbc <;> omega

theorem no_positive_transversal (wf : WellFounded ((· < ·) : A → A → Prop))
    (f : Nat → A) : ¬ ∀ i j, i < j → color (i, f i) (j, f j) ≠ 0 := by
  intro h
  have step (i : Nat) : f (i + 1) < f i := by
    have hi := h i (i + 1) (Nat.lt_succ_self i)
    rw [color_of_lt (Nat.lt_succ_self i)] at hi
    by_cases hh : f (i + 1) < f i
    · exact hh
    · simp [hh] at hi
  have descend (a : A) : ∀ i, f i = a → False := by
    induction a using wf.induction with
    | h a ih =>
      intro i hi
      exact ih (f (i + 1)) (hi ▸ step i) (i + 1) rfl
  exact descend (f 0) 0 rfl

theorem every_finite_prefix (u : Nat → A)
    (hu : ∀ i j, i < j → u i < u j) (N : Nat) :
    ∃ f : Nat → A, ∀ i j, i < j → j < N → color (i, f i) (j, f j) ≠ 0 := by
  refine ⟨fun i => u (N - i), ?_⟩
  intro i j hij hj
  rw [color_of_lt hij]
  have hh : u (N - j) < u (N - i) := hu _ _ (by omega)
  simp [hh]

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.color_symm
#print axioms Erdos1168.TransversalSharpness.no_positive_triangle
#print axioms Erdos1168.TransversalSharpness.no_positive_transversal
#print axioms Erdos1168.TransversalSharpness.every_finite_prefix
