module

public import Erdos1218.CoordinateCollision

/-!
# Local triangle-link refinement

Formalizes the sufficient criterion of PR #19, `research/TRIANGLE-AMALGAMATION.md`
§3 (Svyable/erdos-1168): coarse edge relations `E n` on the well-ordered vertex
set need not be triangle-free. It suffices that, for each coarse index `n` and
each vertex `γ`, the backward link of `γ` in `E n` (the earlier `E n`-neighbours
of `γ`, with the `E n`-edges among them) carries a proper colouring by natural
numbers, and that the union of the `E n` meets every full-sized set.

The refined colour of an edge `βγ` (`β < γ`) in `E n` is the pair
`(n, f n γ β)`, coded by `Nat.pair`. Overlaps between coarse indices are
handled by the least-adjacency colouring of `CoordinateCollision`.

This is an abstract reduction. It does not construct such a family at
`ℵ_(ω+1)`, and no novelty is claimed for the argument.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace Erdos1168.LinkRefinement

variable {V : Type u} [LinearOrder V]

/-- Refined relation number `k = Nat.pair n j`: sorted edges `βγ` of `E n`
whose lower endpoint has colour `j` in the backward link of `γ`. -/
def refined (E : ℕ → Sym2 V → Prop) (f : ℕ → V → V → ℕ) (k : ℕ)
    (e : Sym2 V) : Prop :=
  ∃ β γ : V, β < γ ∧ e = s(β, γ) ∧ E k.unpair.1 e ∧ f k.unpair.1 γ β = k.unpair.2

theorem refined_sorted (E : ℕ → Sym2 V → Prop) (f : ℕ → V → V → ℕ) {k : ℕ}
    {a b : V} (hab : a < b) (h : refined E f k s(a, b)) :
    E k.unpair.1 s(a, b) ∧ f k.unpair.1 b a = k.unpair.2 := by
  obtain ⟨β, γ, hβγ, he, hE, hf⟩ := h
  rcases Sym2.eq_iff.mp he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hE, hf⟩
  · exact (lt_asymm hab hβγ).elim

theorem refined_of_lt (E : ℕ → Sym2 V → Prop) (f : ℕ → V → V → ℕ) {n : ℕ}
    {a b : V} (hab : a < b) (h : E n s(a, b)) :
    refined E f (Nat.pair n (f n b a)) s(a, b) :=
  ⟨a, b, hab, rfl, by simpa using h, by simp⟩

theorem no_sorted_triangle (E : ℕ → Sym2 V → Prop) (f : ℕ → V → V → ℕ)
    (hproper : ∀ (n : ℕ) (γ α β : V), α < γ → β < γ → α ≠ β →
      E n s(α, γ) → E n s(β, γ) → E n s(α, β) → f n γ α ≠ f n γ β)
    {k : ℕ} {α β γ : V} (hαγ : α < γ) (hβγ : β < γ) (hαβ : α ≠ β)
    (h₁ : refined E f k s(α, γ)) (h₂ : refined E f k s(β, γ))
    (h₃ : refined E f k s(α, β)) : False := by
  obtain ⟨hE₁, hf₁⟩ := refined_sorted E f hαγ h₁
  obtain ⟨hE₂, hf₂⟩ := refined_sorted E f hβγ h₂
  obtain ⟨_, _, _, he, hE₃, _⟩ := h₃
  exact hproper _ γ α β hαγ hβγ hαβ hE₁ hE₂ hE₃ (hf₁.trans hf₂.symm)

theorem no_triangle (E : ℕ → Sym2 V → Prop) (f : ℕ → V → V → ℕ)
    (hproper : ∀ (n : ℕ) (γ α β : V), α < γ → β < γ → α ≠ β →
      E n s(α, γ) → E n s(β, γ) → E n s(α, β) → f n γ α ≠ f n γ β)
    (k : ℕ) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : refined E f k s(x, y)) (h₂ : refined E f k s(x, z))
    (h₃ : refined E f k s(y, z)) : False := by
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact no_sorted_triangle E f hproper (hlt.trans h2) h2 hxy h₂ h₃ h₁
    · exact no_sorted_triangle E f hproper hlt h2 hxz h₁ (by rw [Sym2.eq_swap]; exact h₃) h₂
  · rcases lt_or_gt_of_ne hxz with h2 | h2
    · exact no_sorted_triangle E f hproper h2 (hlt.trans h2) hxy h₂ h₃ h₁
    · exact no_sorted_triangle E f hproper hlt h2 hyz (by rw [Sym2.eq_swap]; exact h₁)
        (by rw [Sym2.eq_swap]; exact h₂) h₃

/-- **Link-refinement criterion.** Coarse relations whose backward links are
properly colourable by `ℕ`, and whose union meets every full-sized set, give
the negative partition relation `κ ↛ (κ, (3)_ω)²`. -/
theorem negative_of_link_colouring (κ : Cardinal.{u})
    (E : ℕ → Sym2 κ.ord.ToType → Prop) (f : ℕ → κ.ord.ToType → κ.ord.ToType → ℕ)
    (hproper : ∀ (n : ℕ) (γ α β : κ.ord.ToType), α < γ → β < γ → α ≠ β →
      E n s(α, γ) → E n s(β, γ) → E n s(α, β) → f n γ α ≠ f n γ β)
    (hcover : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ (n : ℕ) (x : κ.ord.ToType), x ∈ A ∧ ∃ y ∈ A, x ≠ y ∧ E n s(x, y)) :
    ¬ CardinalCountableColorRamsey κ := by
  apply CoordinateCollision.negative_of_cover κ (refined E f)
  · exact no_triangle E f hproper
  · intro A hA
    obtain ⟨n, x, hx, y, hy, hne, hE⟩ := hcover A hA
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, x, hx, y, hy, hne, refined_of_lt E f hlt hE⟩
    · refine ⟨Nat.pair n (f n x y), x, hx, y, hy, hne, ?_⟩
      rw [Sym2.eq_swap]
      exact refined_of_lt E f hlt (by rwa [Sym2.eq_swap])

/-- Conversely, any witness yields such data: take the positive colour classes
as coarse relations; their backward links are edgeless, so the constant
colouring is proper. Hence the criterion is an exact reformulation, and its
content lies only in the choice of a tractable coarse family. -/
theorem link_colouring_of_negative (κ : Cardinal.{u})
    (h : ¬ CardinalCountableColorRamsey κ) :
    ∃ (E : ℕ → Sym2 κ.ord.ToType → Prop) (f : ℕ → κ.ord.ToType → κ.ord.ToType → ℕ),
      (∀ (n : ℕ) (γ α β : κ.ord.ToType), α < γ → β < γ → α ≠ β →
        E n s(α, γ) → E n s(β, γ) → E n s(α, β) → f n γ α ≠ f n γ β) ∧
      (∀ A : Set κ.ord.ToType, #A = κ →
        ∃ (n : ℕ) (x : κ.ord.ToType), x ∈ A ∧ ∃ y ∈ A, x ≠ y ∧ E n s(x, y)) := by
  unfold CardinalCountableColorRamsey at h
  push Not at h
  obtain ⟨col, hzero, htri⟩ := h
  refine ⟨fun n e => col e = n + 1, fun _ _ _ => 0, ?_, ?_⟩
  · intro n γ α β hαγ hβγ hαβ h₁ h₂ h₃ _
    exact htri n α β γ hαβ (ne_of_lt hαγ) (ne_of_lt hβγ) h₃ h₁ h₂
  · intro A hA
    by_contra hno
    push Not at hno
    refine hzero A ?_ hA
    intro x hx y hy hne
    by_contra hc
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
    exact hno n x hx y hy hne hn

/-- The link-refinement criterion is equivalent to the negative relation. -/
theorem negative_iff_link_colouring (κ : Cardinal.{u}) :
    ¬ CardinalCountableColorRamsey κ ↔
    ∃ (E : ℕ → Sym2 κ.ord.ToType → Prop) (f : ℕ → κ.ord.ToType → κ.ord.ToType → ℕ),
      (∀ (n : ℕ) (γ α β : κ.ord.ToType), α < γ → β < γ → α ≠ β →
        E n s(α, γ) → E n s(β, γ) → E n s(α, β) → f n γ α ≠ f n γ β) ∧
      (∀ A : Set κ.ord.ToType, #A = κ →
        ∃ (n : ℕ) (x : κ.ord.ToType), x ∈ A ∧ ∃ y ∈ A, x ≠ y ∧ E n s(x, y)) :=
  ⟨link_colouring_of_negative κ, fun ⟨E, f, hp, hc⟩ => negative_of_link_colouring κ E f hp hc⟩

end Erdos1168.LinkRefinement

#print axioms Erdos1168.LinkRefinement.no_triangle
#print axioms Erdos1168.LinkRefinement.negative_of_link_colouring
#print axioms Erdos1168.LinkRefinement.negative_iff_link_colouring
