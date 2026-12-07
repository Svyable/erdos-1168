module

public import Erdos1218.RadoReduction

/-!
# Club domination for the Erdős–Rado triple graph

The paper theorem calculates the cofinality of the local chromatic
ideal using the generalized dominating number, not the full powerset.
This file isolates the bounded-fiber and independent-cover scheduling
arguments. The club arithmetic is a separate paper proof.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.RadoReduction

namespace Erdos1168.RadoClubDomination

/-- A fiber with third coordinates unbounded above. -/
def Tall {X : Type} [LinearOrder X] (S : Set (Triple X)) (a b : X) : Prop :=
  ∀ t : X, ∃ c : X, t < c ∧ (a,b,c) ∈ S

/-- A first coordinate having unboundedly many tall second-coordinate fibers. -/
def Rich {X : Type} [LinearOrder X] (S : Set (Triple X)) (a : X) : Prop :=
  ∀ t : X, ∃ b : X, t < b ∧ Tall S a b

/-- An independent set cannot have unboundedly many rich first coordinates. -/
theorem rich_bounded {X : Type} [LinearOrder X] (x0 : X)
    (S : Set (Triple X)) (hS : Independent S) :
    ∃ a0 : X, ∀ a : X, Rich S a → a ≤ a0 := by
  classical
  by_contra! h
  obtain ⟨a, ha, -⟩ := h x0
  obtain ⟨b, hab, hb⟩ := ha a
  obtain ⟨d, hd, hbd⟩ := h b
  obtain ⟨c, hdc, hc⟩ := hb d
  obtain ⟨e, hce, he⟩ := hd c
  obtain ⟨f, -, hf⟩ := he e
  exact hS (a,b,c) hc (d,e,f) hf (Or.inl ⟨hab.trans hbd, hbd, hdc, hce⟩)

/-- Every independent set of triples is contained in three bounded-fiber
regions: a bounded first coordinate, a pointwise bounded second coordinate,
or a pointwise bounded third coordinate. This is the order-theoretic core
of the club-envelope theorem; club closure itself is a separate paper step. -/
theorem independent_fiber_envelope {X : Type} [LinearOrder X] (x0 : X)
    (S : Set (Triple X)) (hS : Independent S) :
    ∃ a0 : X, ∃ f : X → X, ∃ g : X → X → X,
      ∀ p ∈ S, p.1 ≤ a0 ∨ p.2.1 ≤ f p.1 ∨ p.2.2 ≤ g p.1 p.2.1 := by
  classical
  obtain ⟨a0, ha0⟩ := rich_bounded x0 S hS
  have hf (a : X) : ∃ b0 : X, a0 < a → ∀ b : X, Tall S a b → b ≤ b0 := by
    by_cases ha : a0 < a
    · have hn : ¬ Rich S a := fun hr => (not_le_of_gt ha) (ha0 a hr)
      have hbound : ∃ b0 : X, ∀ b : X, Tall S a b → b ≤ b0 := by
        by_contra! hh
        apply hn
        intro t
        obtain ⟨b, hb, hlt⟩ := hh t
        exact ⟨b, hlt, hb⟩
      obtain ⟨b0, hb0⟩ := hbound
      exact ⟨b0, fun _ => hb0⟩
    · exact ⟨x0, fun h => (ha h).elim⟩
  choose f hf using hf
  have hg (a b : X) : ∃ c0 : X, a0 < a → f a < b →
      ∀ c : X, (a,b,c) ∈ S → c ≤ c0 := by
    by_cases h : a0 < a ∧ f a < b
    · have hn : ¬ Tall S a b := fun ht => (not_le_of_gt h.2) (hf a h.1 b ht)
      have hbound : ∃ c0 : X, ∀ c : X, (a,b,c) ∈ S → c ≤ c0 := by
        by_contra! hh
        apply hn
        intro t
        obtain ⟨c, hc, hlt⟩ := hh t
        exact ⟨c, hlt, hc⟩
      obtain ⟨c0, hc0⟩ := hbound
      exact ⟨c0, fun _ _ => hc0⟩
    · exact ⟨x0, fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose g hg using hg
  refine ⟨a0, f, g, ?_⟩
  intro p hp
  by_cases ha : p.1 ≤ a0
  · exact Or.inl ha
  by_cases hb : p.2.1 ≤ f p.1
  · exact Or.inr (Or.inl hb)
  exact Or.inr (Or.inr (hg p.1 p.2.1 (lt_of_not_ge ha) (lt_of_not_ge hb) p.2.2 hp))


/-- Infinitely-often containment in a union of at most μ independent
entries suffices. Unlike exact-set capture, this permits a low-chromatic
envelope for an independent projection. -/
theorem negative_of_independent_cover_slaloms (X : ℕ → Type)
    [∀ n, LinearOrder (X n)] (x0 : ∀ n, X n)
    (μ : ℕ → Cardinal.{0})
    (hμ : ∀ n : ℕ, ℵ_ (n : Ordinal) ≤ μ n)
    (hX : ∀ n, μ n < Order.cof (X n))
    (A : Type) (F : A → ∀ n, Set (Set (Triple (X n))))
    (hA : #A ≤ ℵ_ (ω + 1))
    (hsmall : ∀ a n, #(F a n) ≤ μ n)
    (hcov : ∀ D : ∀ n, Set (Triple (X n)), (∀ n, Independent (D n)) →
      ∃ a : A, ∀ N : ℕ, ∃ n, N ≤ n ∧ D n ⊆ ⋃ S : {S // S ∈ F a n ∧ Independent S}, S.1) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  have hA' : #A ≤ #Vtx := by rw [mk_Vtx]; exact hA
  obtain ⟨index⟩ := (Cardinal.le_def _ _).mp hA'
  have hrow (β : Vtx) (n : ℕ) :
      ∃ p : Triple (X n), ∀ i : Active index β n, ∀ S ∈ F i.1.1 n,
        Independent S → p ∉ S := by
    let U : Set (Set (Triple (X n))) := ⋃ i : Active index β n, F i.1.1 n
    let T : Set (Set (Triple (X n))) := {S | S ∈ U ∧ Independent S}
    have hμinf : ℵ₀ ≤ μ n := (aleph0_le_aleph _).trans (hμ n)
    have hU : #U ≤ μ n :=
      (mk_iUnion_le_mul (fun i : Active index β n => F i.1.1 n)
        (fun i => hsmall i.1.1 n)).trans
        ((mul_le_mul' ((mk_active_le index β n).trans (hμ n)) le_rfl).trans
          (mul_eq_self hμinf).le)
    have hT : #T ≤ μ n := (mk_le_mk_of_subset (show T ⊆ U from fun _ h => h.1)).trans hU
    obtain ⟨p, hp⟩ := exists_outside_small_union (x0 n)
      (fun S : T => S.1) (hT.trans_lt (hX n)) (fun S => S.2.2)
    refine ⟨p, ?_⟩
    intro i S hS hI
    exact hp ⟨S, ⟨mem_iUnion.mpr ⟨i, hS⟩, hI⟩⟩
  choose row hr using hrow
  let adj (n : ℕ) : Sym2 Vtx → Prop :=
    Sym2.lift ⟨fun x y => Adjacent (row x n) (row y n),
      fun x y => propext or_comm⟩
  have adj_iff (n : ℕ) (x y : Vtx) :
      adj n s(x,y) ↔ Adjacent (row x n) (row y n) := Iff.rfl
  apply Erdos1168.CoordinateCollision.negative_of_cover (ℵ_ (ω + 1)) adj
  · intro n x y z _ _ _ h₁ h₂ h₃
    exact no_triangle ((adj_iff n x y).mp h₁) ((adj_iff n x z).mp h₂)
      ((adj_iff n y z).mp h₃)
  · intro Y hY
    by_contra! hn
    let D (n : ℕ) : Set (Triple (X n)) := {p | ∃ β ∈ Y, row β n = p}
    have hD (n : ℕ) : Independent (D n) := by
      intro p hp q hq he
      obtain ⟨β, hβ, rfl⟩ := hp
      obtain ⟨γ, hγ, rfl⟩ := hq
      by_cases h : β = γ
      · subst γ
        exact adjacent_irrefl _ he
      · exact hn n β hβ γ hγ h ((adj_iff n β γ).mpr he)
    obtain ⟨i, hi⟩ := hcov D hD
    obtain ⟨β, hβ, hiβ⟩ := exists_later Y hY (index i)
    let j : Earlier index β := ⟨i, hiβ⟩
    obtain ⟨m, hm⟩ := exists_lt_cut (earlierSlot index β j)
    obtain ⟨n, hmn, hcap⟩ := hi m
    have hj : earlierSlot index β j < cut n :=
      hm.trans_le (cut_strictMono.monotone hmn)
    let k : Active index β n := ⟨j, hj⟩
    have hmemb : row β n ∈ D n := ⟨β, hβ, rfl⟩
    obtain ⟨S, hS⟩ := mem_iUnion.mp (hcap hmemb)
    exact hr β n k S.1 S.2.1 S.2.2 hS


end Erdos1168.RadoClubDomination

#print axioms Erdos1168.RadoClubDomination.rich_bounded
#print axioms Erdos1168.RadoClubDomination.independent_fiber_envelope
#print axioms Erdos1168.RadoClubDomination.negative_of_independent_cover_slaloms
