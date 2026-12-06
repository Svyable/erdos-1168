module

public import Erdos1218.CoordinateCollision

/-!
# Triangle-amalgamating catalogues

A countable catalogue of families of partial edge decisions suffices.
Three decisions for a triangle in the same catalogue entry must be
jointly extendible. No single global binary label for a vertex is needed.

This is the combinatorial core of reflection through sigma-3-linked
forcing; no forcing semantics or claim of unconditional existence is
formalized here.
-/

@[expose] public section

open Cardinal Ordinal

universe u v

namespace Erdos1168.TriangleAmalgamation

theorem negative_of_consistent_catalogue (κ : Cardinal.{u}) {P : Type v}
    (Allows : P → Sym2 κ.ord.ToType → ℕ → Prop)
    (catalogue : ℕ → Set P) (label : ℕ → ℕ)
    (hvalid : ∀ (p : P) (m : ℕ) (x y z : κ.ord.ToType),
      x ≠ y → x ≠ z → y ≠ z →
      Allows p s(x, y) m → Allows p s(x, z) m →
      Allows p s(y, z) m → False)
    (hjoint : ∀ (n : ℕ) (p q r : P),
      p ∈ catalogue n → q ∈ catalogue n → r ∈ catalogue n →
      ∃ w : P, ∀ (e : Sym2 κ.ord.ToType) (m : ℕ),
        (Allows p e m ∨ Allows q e m ∨ Allows r e m) → Allows w e m)
    (hcover : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ (n : ℕ) (x : κ.ord.ToType), x ∈ A ∧
        ∃ y ∈ A, x ≠ y ∧
          ∃ p ∈ catalogue n, Allows p s(x, y) (label n)) :
    ¬ CardinalCountableColorRamsey κ := by
  let adj : ℕ → Sym2 κ.ord.ToType → Prop :=
    fun n e => ∃ p ∈ catalogue n, Allows p e (label n)
  apply CoordinateCollision.negative_of_cover κ adj
  · intro n x y z hxy hxz hyz h₁ h₂ h₃
    obtain ⟨p, hp, he₁⟩ := h₁
    obtain ⟨q, hq, he₂⟩ := h₂
    obtain ⟨r, hr, he₃⟩ := h₃
    obtain ⟨w, hw⟩ := hjoint n p q r hp hq hr
    exact hvalid w (label n) x y z hxy hxz hyz
      (hw _ _ (Or.inl he₁))
      (hw _ _ (Or.inr (Or.inl he₂)))
      (hw _ _ (Or.inr (Or.inr he₃)))
  · exact hcover

end Erdos1168.TriangleAmalgamation

#print axioms Erdos1168.TriangleAmalgamation.negative_of_consistent_catalogue
