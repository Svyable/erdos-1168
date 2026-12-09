module

public import Erdos1218.RainbowClique

/-! # Large oriented rectangles by block expansion

The large-star lemma is enough to obtain a rectangle system after
duplicating vertices into blocks. No strong-limit hypothesis or
large-left rectangle extraction in the original coloring is needed.
This changes the vertex set and coloring, rather than pruning the
original coloring to large rectangles. -/

@[expose] public section

open Cardinal Set
open Erdos1168.RainbowClique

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
  classical
  by_contra! hs
  let Q : Set V := Prod.fst '' A
  let f (p : A) : Q × B :=
    (⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, p.1.2)
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : Q × B => z.1.1) he
    · exact congrArg Prod.snd he
  have h := mk_le_of_injective hf
  simp only [mk_prod, lift_id] at h
  exact (not_le_of_gt hA) (h.trans
    ((mul_le_mul' hs hB).trans (mul_eq_self hμ).le))

theorem rectangle_sizes (μ : Cardinal.{0}) (hB : #B = μ) (b : B)
    (c : Sym2 V → ℕ) (x : V) (n : ℕ) :
    #(LeftBlock B x) = μ ∧
      (RightBlock B μ c x n = ∅ ∨ μ < #(RightBlock B μ c x n)) ∧
      (∀ p ∈ LeftBlock B x, ∀ q ∈ RightBlock B μ c x n, p.1 < q.1) := by
  classical
  let e : B ≃ LeftBlock B x :=
    { toFun := fun z => ⟨(x,z), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext p.2.symm rfl) }
  refine ⟨(mk_congr e).symm.trans hB, ?_, ?_⟩
  · by_cases h : μ < #(LaterStar c x n)
    · right
      let f (y : LaterStar c x n) : RightBlock B μ c x n :=
        ⟨(y.1,b), by simp only [RightBlock, if_pos h, mem_setOf_eq]; exact y.2⟩
      have hf : Function.Injective f := by
        intro y z he
        exact Subtype.ext (congrArg (fun p : RightBlock B μ c x n => p.1.1) he)
      exact h.trans_le (mk_le_of_injective hf)
    · left
      simp only [RightBlock, if_neg h]
  · intro p hp q hq
    by_cases h : μ < #(LaterStar c x n)
    · have hq' : q.1 ∈ LaterStar c x n := by
        simpa only [RightBlock, if_pos h, mem_setOf_eq] using hq
      have hp' : p.1 = x := hp
      rw [hp']
      exact hq'.1
    · simp only [RightBlock, if_neg h, mem_empty_iff_false] at hq

theorem layer_edge_projects (μ : Cardinal.{0}) (c : Sym2 V → ℕ)
    (n : ℕ) (p q : V × B) (h : LayerEdge μ c n p q) :
    p.1 ≠ q.1 ∧ c s(p.1,q.1) = n+1 := by
  classical
  have one (x : V) (a b : V × B) (ha : a ∈ LeftBlock B x)
      (hb : b ∈ RightBlock B μ c x n) :
      a.1 ≠ b.1 ∧ c s(a.1,b.1) = n+1 := by
    by_cases h : μ < #(LaterStar c x n)
    · have hb' : b.1 ∈ LaterStar c x n := by
        simpa only [RightBlock, if_pos h, mem_setOf_eq] using hb
      have ha' : a.1 = x := ha
      rw [ha']
      exact ⟨hb'.1.ne, hb'.2⟩
    · simp only [RightBlock, if_neg h, mem_empty_iff_false] at hb
  obtain ⟨x, hpq | hqp⟩ := h
  · exact one x p q hpq.1 hpq.2
  · obtain ⟨hne, hc⟩ := one x q p hqp.1 hqp.2
    exact ⟨hne.symm, by rw [Sym2.eq_swap]; exact hc⟩

theorem layer_triangle_free (μ : Cardinal.{0}) (c : Sym2 V → ℕ)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (n : ℕ) (p q r : V × B)
    (hpq : LayerEdge μ c n p q) (hpr : LayerEdge μ c n p r)
    (hqr : LayerEdge μ c n q r) : False := by
  obtain ⟨h₁, hc₁⟩ := layer_edge_projects μ c n p q hpq
  obtain ⟨h₂, hc₂⟩ := layer_edge_projects μ c n p r hpr
  obtain ⟨h₃, hc₃⟩ := layer_edge_projects μ c n q r hqr
  exact htri n _ _ _ h₁ h₂ h₃ hc₁ hc₂ hc₃

theorem rectangles_hit (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hB : #B ≤ μ) (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ)
    (hhit : ∀ A : Set V, μ < #A →
      ¬ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0))
    (A : Set (V × B)) (hA : μ < #A) :
    ∃ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, LayerEdge μ c n x y := by
  classical
  let Q : Set V := Prod.fst '' A
  have hQ : μ < #Q := large_projection μ hμ hB A hA
  obtain ⟨x, hx, n, hstar⟩ | ⟨M, _, hM, hz⟩ :=
    large_star_or_zero c hμ Q hQ
  · let S : Set V := Q ∩ LaterStar c x n
    have hS : μ < #S := by
      by_contra! hs
      have hsub : star c Q x n ⊆ Iic x ∪ S := by
        intro y hy
        by_cases h : x < y
        · exact Or.inr ⟨hy.1, h, hy.2.2⟩
        · exact Or.inl (le_of_not_gt h)
      exact (not_le_of_gt hstar) ((mk_le_mk_of_subset hsub).trans
        ((mk_union_le _ _).trans ((add_le_add (hinit x) hs).trans (add_eq_self hμ).le)))
    have hglobal : μ < #(LaterStar c x n) :=
      hS.trans_le (mk_le_mk_of_subset (show S ⊆ LaterStar c x n from inter_subset_right))
    have hne : S.Nonempty := by
      by_contra! hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, mk_empty] at hS
      exact (not_lt_of_ge (zero_le μ)) hS
    obtain ⟨y, hyQ, hy⟩ := hne
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hyQ
    refine ⟨n, p, hp, q, hq, x, Or.inl ⟨hpx, ?_⟩⟩
    simp only [RightBlock, if_pos hglobal, mem_setOf_eq, hqy]
    exact hy
  · exact (hhit M hM hz).elim

end Erdos1168.StarBlowup

#print axioms Erdos1168.StarBlowup.large_projection
#print axioms Erdos1168.StarBlowup.rectangle_sizes
#print axioms Erdos1168.StarBlowup.layer_edge_projects
#print axioms Erdos1168.StarBlowup.layer_triangle_free
#print axioms Erdos1168.StarBlowup.rectangles_hit
