module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Order.WellFounded

/-!
# Greedy independent extensions beyond a small chromatic envelope

A triangle-free graph not coverable by `μ` independent sets admits a
vertex outside any `μ`-indexed independent cover, any small forbidden
set, and the neighborhoods of any small previous set.

Greedy selection driven by binary bits is stable below a fixed prefix.
The two lemmas isolate the pure combinatorial ingredients of the
Cohen obstruction in research/GENERAL-GREEDY-COHEN.md. Forcing itself
is not formalized here.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.GreedyEnvelope

universe u

variable {V : Type u}

/-- Independence includes the diagonal (as appropriate for irreflexive graphs). -/
def Independent (adj : V → V → Prop) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y

/-- No family of at most μ independent sets covers the vertices. -/
def LargeChromatic (adj : V → V → Prop) (μ : Cardinal.{u}) : Prop :=
  ∀ (J : Type u), #J ≤ μ → ∀ F : J → Set V,
    (∀ j, Independent adj (F j)) → ∃ x, ∀ j, x ∉ F j

theorem neighborhood_independent (adj : V → V → Prop)
    (htri : ∀ x y z, adj x y → adj x z → adj y z → False) (x : V) :
    Independent adj {y | adj x y} := by
  intro y hy z hz hyz
  exact htri x y z hy hz hyz

/-- Simultaneously avoid a small independent-set envelope, a small
forbidden set, and every neighbor of the previous small set. -/
theorem extend_outside (adj : V → V → Prop) (μ : Cardinal.{u})
    (hμ : ℵ₀ ≤ μ) (hirr : ∀ x, ¬ adj x x)
    (htri : ∀ x y z, adj x y → adj x z → adj y z → False)
    (hlarge : LargeChromatic adj μ)
    (A : Type u) (F : A → Set V) (hA : #A ≤ μ)
    (hF : ∀ a, Independent adj (F a))
    (P B : Set V) (hP : #P ≤ μ) (hB : #B ≤ μ) :
    ∃ x : V, x ∉ B ∧ (∀ a, x ∉ F a) ∧ ∀ p ∈ P, ¬ adj p x := by
  classical
  let G : A ⊕ (P ⊕ B) → Set V
    | Sum.inl a => F a
    | Sum.inr (Sum.inl p) => {x | adj p.1 x}
    | Sum.inr (Sum.inr b) => {b.1}
  have hJ : #(A ⊕ (P ⊕ B)) ≤ μ := by
    simp only [mk_sum, lift_id]
    exact (add_le_add hA ((add_le_add hP hB).trans (add_eq_self hμ).le)).trans
      (add_eq_self hμ).le
  have hG (j : A ⊕ (P ⊕ B)) : Independent adj (G j) := by
    rcases j with a | (p | b)
    · exact hF a
    · exact neighborhood_independent adj htri p.1
    · intro x hx y hy
      have hx' : x = b.1 := mem_singleton_iff.mp hx
      have hy' : y = b.1 := mem_singleton_iff.mp hy
      rw [hx', hy']
      exact hirr b.1
  obtain ⟨x, hx⟩ := hlarge _ hJ G hG
  refine ⟨x, ?_, fun a => hx (Sum.inl a), ?_⟩
  · intro hb
    exact hx (Sum.inr (Sum.inr ⟨x, hb⟩)) (by simp [G])
  · intro p hp he
    exact hx (Sum.inr (Sum.inl ⟨p, hp⟩)) he

section Greedy

variable [LinearOrder V] [WellFoundedLT V]

/-- Scan the well-order, selecting a bit-one vertex exactly when it has
no edge from an earlier selected vertex. -/
noncomputable def selected (adj : V → V → Prop) (bits : V → Bool) : V → Bool := by
  classical
  exact wellFounded_lt.fix (fun x prev =>
    if bits x = true ∧ (∀ y (hy : y < x), prev y hy = true → ¬ adj y x)
      then true else false)

theorem selected_eq (adj : V → V → Prop) (bits : V → Bool) (x : V) :
    selected adj bits x = true ↔
      bits x = true ∧ ∀ y, y < x → selected adj bits y = true → ¬ adj y x := by
  classical
  have h : selected adj bits x =
      (if bits x = true ∧ (∀ y, y < x → selected adj bits y = true → ¬ adj y x)
        then true else false) := by
    unfold selected
    rw [WellFounded.fix_eq]
  rw [h]
  split <;> simp_all

/-- The selected vertices form an independent set. -/
theorem selected_independent (adj : V → V → Prop)
    (hsym : ∀ x y, adj x y ↔ adj y x) (hirr : ∀ x, ¬ adj x x)
    (bits : V → Bool) : Independent adj {x | selected adj bits x = true} := by
  intro x hx y hy he
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact ((selected_eq adj bits y).mp hy).2 x hlt hx he
  · exact hirr x he
  · exact ((selected_eq adj bits x).mp hx).2 y hgt hy ((hsym x y).mp he)

/-- Selection below a cutoff depends only on bits below that cutoff. -/
theorem prefix_stable (adj : V → V → Prop) (b c : V → Bool) (t : V)
    (hbits : ∀ x, x < t → b x = c x) :
    ∀ x, x < t → selected adj b x = selected adj c x := by
  let wf : WellFounded (fun a b : V => a < b) := wellFounded_lt
  intro x
  refine wf.induction (C := fun x => x < t → selected adj b x = selected adj c x) x ?_
  intro x ih hx
  have hsame : ∀ y, y < x → selected adj b y = selected adj c y :=
    fun y hy => ih y hy (hy.trans hx)
  have hiff : selected adj b x = true ↔ selected adj c x = true := by
    rw [selected_eq, selected_eq, hbits x hx]
    constructor
    · rintro ⟨hb, ha⟩
      exact ⟨hb, fun y hy hc => ha y hy ((hsame y hy).trans hc)⟩
    · rintro ⟨hb, ha⟩
      exact ⟨hb, fun y hy hc => ha y hy ((hsame y hy).symm.trans hc)⟩
  cases hb : selected adj b x <;> cases hc : selected adj c x <;>
    simp_all

/-- With the earlier bits fixed and all intervening bits zero, a new
compatible vertex whose bit is one must be selected. -/
theorem selected_after_zero_gap (adj : V → V → Prop) (b c : V → Bool)
    (t x : V) (_htx : t ≤ x)
    (hbits : ∀ y, y < t → b y = c y)
    (hzero : ∀ y, t ≤ y → y < x → c y = false)
    (hone : c x = true)
    (hcompat : ∀ y, y < t → selected adj b y = true → ¬ adj y x) :
    selected adj c x = true := by
  apply (selected_eq adj c x).mpr
  refine ⟨hone, ?_⟩
  intro y hy hsel
  by_cases hyt : y < t
  · apply hcompat y hyt
    exact (prefix_stable adj b c t hbits y hyt).trans hsel
  · have h1 := ((selected_eq adj c y).mp hsel).1
    rw [hzero y (le_of_not_gt hyt) hy] at h1
    contradiction

end Greedy

end Erdos1168.GreedyEnvelope

#print axioms Erdos1168.GreedyEnvelope.extend_outside
#print axioms Erdos1168.GreedyEnvelope.selected_independent
#print axioms Erdos1168.GreedyEnvelope.prefix_stable
#print axioms Erdos1168.GreedyEnvelope.selected_after_zero_gap
