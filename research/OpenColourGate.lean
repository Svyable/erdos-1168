module

public import Init.Classical

/-! # Neighbourhood-hit coding for triangle-free relations -/

@[expose] public section

namespace Erdos1168.OpenColourGate

universe u v

/-- A set of witnesses meeting every nonempty neighbourhood gives a proper
code for a triangle-free symmetric relation. Isolated vertices use `none`. -/
theorem exists_proper_neighborhood_code {X : Type u} {I : Type v} (E : X → X → Prop)
    (D : I → X) (hsymm : ∀ {x y : X}, E x y → E y x)
    (htriangle : ∀ {x y z : X}, E x y → E x z → E y z → False)
    (hhit : ∀ x, (∃ y, E x y) → ∃ i, E x (D i)) :
    ∃ f : X → Option I, ∀ {x y : X}, E x y → f x ≠ f y := by
  classical
  let f : X → Option I := fun x =>
    if hx : ∃ y, E x y then some (Classical.choose (hhit x hx)) else none
  refine ⟨f, ?_⟩
  intro x y hxy hcode
  have hx : ∃ z, E x z := ⟨y, hxy⟩
  have hy : ∃ z, E y z := ⟨x, hsymm hxy⟩
  have hi : Classical.choose (hhit x hx) = Classical.choose (hhit y hy) := by
    simpa [f, hx, hy] using hcode
  exact htriangle hxy (Classical.choose_spec (hhit x hx))
    (hi.symm ▸ Classical.choose_spec (hhit y hy))

/-- A common code for the positive edge colours is constant only on zero
edges (here represented by pairs outside all the positive relations). -/
theorem exists_palette_code {X : Type u} {I : Nat → Type v}
    (E : Nat → X → X → Prop) (D : ∀ n, I n → X)
    (hsymm : ∀ n {x y : X}, E n x y → E n y x)
    (htriangle : ∀ n {x y z : X}, E n x y → E n x z → E n y z → False)
    (hhit : ∀ n x, (∃ y, E n x y) → ∃ i, E n x (D n i)) :
    ∃ F : X → (∀ n, Option (I n)), ∀ {x y : X}, F x = F y → ∀ n, ¬ E n x y := by
  let f := fun n => Classical.choose
    (exists_proper_neighborhood_code (E n) (D n) (hsymm n) (htriangle n) (hhit n))
  refine ⟨fun x n => f n x, ?_⟩
  intro x y h n he
  exact Classical.choose_spec
    (exists_proper_neighborhood_code (E n) (D n) (hsymm n) (htriangle n) (hhit n))
    he (congrFun h n)

end Erdos1168.OpenColourGate

#print axioms Erdos1168.OpenColourGate.exists_proper_neighborhood_code
#print axioms Erdos1168.OpenColourGate.exists_palette_code
