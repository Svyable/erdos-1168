module

public import Erdos1218.FCDefs
public import Erdos1218.FirstDifference

/-!
# Wiring the binary meet obstruction to `CardinalCountableColorRamsey`

`Erdos1218/FirstDifference.lean` proves that a binary meet (first-difference) colouring of
at least `κ` sequences, with `2 ^ ℵ₀ < cf κ`, has a `0`-homogeneous set of size at least `κ`
or a monochromatic positive triangle. That statement is phrased for `mcol x h`, not for the
colouring type used by `CardinalCountableColorRamsey`.

This file states the same fact in exactly the form of one instance of the
`CardinalCountableColorRamsey` disjunction, for an arbitrary colouring
`col : Sym2 κ.ord.ToType → ℕ` that agrees with some `mcol x h` on distinct pairs. As a
corollary, under `2 ^ ℵ₀ < ℵ_ω` (the residual ZFC case of Erdős 1168), no colouring that
witnesses `¬ CardinalCountableColorRamsey ℵ_(ω+1)` is a binary meet colouring, whatever
well-order indexes the sequences.

This is a restriction on proof methods, not progress on the negative relation itself.
AI-assisted development. No novelty is claimed.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.FirstDifference

/-- `col` is a binary meet colouring along the well-order `J`: on distinct pairs it is the
colour `h` of the meet node of the sequences `x a` and `x b`. -/
def IsMeetColoring (J : Type) [LinearOrder J] [WellFoundedLT J] {κ : Cardinal.{0}}
    (col : Sym2 κ.ord.ToType → ℕ) : Prop :=
  ∃ (x : κ.ord.ToType → J → Bool) (h : J × (J → Option Bool) → ℕ),
    ∀ a b, a ≠ b → col s(a, b) = mcol x h a b

/-- The `CardinalCountableColorRamsey κ` disjunction for one colouring `col`. -/
def RamseyAlternative {κ : Cardinal.{0}} (col : Sym2 κ.ord.ToType → ℕ) : Prop :=
  (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧ #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧ col s(x, z) = n + 1 ∧ col s(y, z) = n + 1)

/-- `CardinalCountableColorRamsey κ` is exactly `RamseyAlternative` for every colouring. -/
theorem cardinalCountableColorRamsey_iff (κ : Cardinal.{0}) :
    CardinalCountableColorRamsey κ ↔ ∀ col : Sym2 κ.ord.ToType → ℕ, RamseyAlternative col :=
  Iff.rfl

/-- Binary meet colourings satisfy the Ramsey alternative once `2 ^ ℵ₀ < cf κ`. -/
theorem ramseyAlternative_of_isMeetColoring (J : Type) [LinearOrder J] [WellFoundedLT J]
    (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hcont : (2 : Cardinal.{0}) ^ ℵ₀ < κ.ord.cof)
    (col : Sym2 κ.ord.ToType → ℕ) (hmeet : IsMeetColoring J col) :
    RamseyAlternative col := by
  obtain ⟨x, h, hcol⟩ := hmeet
  rcases homogeneous_or_triangle_above_continuum_cof κ hκ hcont x h (mk_ord_toType κ).ge with
    ⟨B, hB, hBh⟩ | ⟨a, b, c, n, hab, hac, hbc, h1, h2, h3⟩
  · refine Or.inl ⟨B, fun a ha b hb hne => (hcol a b hne).trans (hBh a ha b hb hne), ?_⟩
    exact le_antisymm ((mk_set_le B).trans (mk_ord_toType κ).le) hB
  · exact Or.inr ⟨n, a, b, c, hab, hac, hbc, (hcol a b hab).trans h1,
      (hcol a c hac).trans h2, (hcol b c hbc).trans h3⟩

/-- A colouring witnessing the failure of the Ramsey alternative is never a binary meet
colouring when `2 ^ ℵ₀ < cf κ`. -/
theorem not_isMeetColoring_of_witness (J : Type) [LinearOrder J] [WellFoundedLT J]
    (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hcont : (2 : Cardinal.{0}) ^ ℵ₀ < κ.ord.cof)
    (col : Sym2 κ.ord.ToType → ℕ) (hwit : ¬ RamseyAlternative col) :
    ¬ IsMeetColoring J col :=
  fun hmeet => hwit (ramseyAlternative_of_isMeetColoring J κ hκ hcont col hmeet)

/-- **Residual case of Erdős 1168.** If `2 ^ ℵ₀ < ℵ_ω`, no colouring witnessing
`¬ CardinalCountableColorRamsey ℵ_(ω+1)` is a binary meet colouring along any well-order
in `Type`. -/
theorem not_isMeetColoring_aleph_omega_succ (J : Type) [LinearOrder J] [WellFoundedLT J]
    (hcont : (2 : Cardinal.{0}) ^ ℵ₀ < ℵ_ ω)
    (col : Sym2 (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType → ℕ) (hwit : ¬ RamseyAlternative col) :
    ¬ IsMeetColoring J col := by
  have hreg : (ℵ_ (ω + 1) : Cardinal.{0}).IsRegular := isRegular_aleph_add_one ω
  refine not_isMeetColoring_of_witness J _ hreg.aleph0_le ?_ col hwit
  rw [hreg.cof_ord]
  exact hcont.trans (aleph_lt_aleph.mpr (Order.lt_add_one_iff.mpr le_rfl))

end Erdos1168.FirstDifference

#print axioms Erdos1168.FirstDifference.cardinalCountableColorRamsey_iff
#print axioms Erdos1168.FirstDifference.ramseyAlternative_of_isMeetColoring
#print axioms Erdos1168.FirstDifference.not_isMeetColoring_of_witness
#print axioms Erdos1168.FirstDifference.not_isMeetColoring_aleph_omega_succ
