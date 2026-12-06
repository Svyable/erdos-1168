module

public import Erdos1218.EHR1168
public import Erdos1218.CoordinateCollision

/-!
# Erdős–Rado triple graph and a two-product reduction

The local graph is the construction of Erdős–Rado, JLMS 35 (1960),
445–448, Lemmas 4–5, https://www.renyi.hu/~p_erdos/1960-01.pdf.
A direct cofinal-fiber proof avoids ordinal-product arithmetic at
regular cardinals. Independent-set slaloms then give a negative arrow
by least adjacency, without prefix-tree assumptions.

This is a conditional reduction, not a ZFC solution of Erdős 1168.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.RadoReduction

section Local

variable {X C : Type} [LinearOrder X]

abbrev Triple (X : Type) := X × X × X

def Forward (p q : Triple X) : Prop :=
  p.1 < q.1 ∧ p.2.1 < q.1 ∧ q.1 < p.2.2 ∧ p.2.2 < q.2.1

def Adjacent (p q : Triple X) : Prop := Forward p q ∨ Forward q p

def Independent (S : Set (Triple X)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ Adjacent p q

theorem adjacent_irrefl (p : Triple X) : ¬ Adjacent p p := by
  rintro (h | h)
  all_goals exact (lt_irrefl _) h.1

theorem forward_triangle {a b c : Triple X}
    (hab : Forward a b) (hac : Forward a c) (hbc : Forward b c) : False :=
  (not_lt_of_ge hac.2.2.1.le) (hab.2.2.2.trans hbc.2.1)

theorem no_triangle {a b c : Triple X}
    (hab : Adjacent a b) (hac : Adjacent a c) (hbc : Adjacent b c) : False := by
  rcases hab with hab | hba <;> rcases hac with hac | hca <;>
    rcases hbc with hbc | hcb
  · exact forward_triangle hab hac hbc
  · exact forward_triangle hac hab hcb
  · exact (lt_irrefl _) (hca.1.trans (hab.1.trans hbc.1))
  · exact forward_triangle hca hcb hab
  · exact forward_triangle hba hbc hac
  · exact (lt_irrefl _) (hba.1.trans (hac.1.trans hcb.1))
  · exact forward_triangle hbc hba hca
  · exact forward_triangle hcb hca hba

/-- A coloring with fewer colors than the cofinality has a cofinal fiber. -/
theorem cofinal_color (f : X → C) (hC : #C < Order.cof X) :
    ∃ c : C, ∀ t : X, ∃ x : X, t < x ∧ f x = c := by
  classical
  by_contra! hn
  choose b hb using hn
  have hc : IsCofinal (range b) := by
    intro x
    refine ⟨b (f x), ⟨f x, rfl⟩, ?_⟩
    by_contra! hlt
    exact hb (f x) x hlt rfl
  exact (not_le_of_gt hC) ((Order.cof_le hc).trans mk_range_le)

/-- Every coloring of the triple graph using fewer than cof(X) colors
has a monochromatic edge. This is a direct regular-cardinal proof of
the Erdős–Rado chromatic lower bound. -/
theorem edge_of_coloring (x0 : X) (f : Triple X → C)
    (hC : #C < Order.cof X) :
    ∃ p q : Triple X, Adjacent p q ∧ f p = f q := by
  classical
  have h2 (a b : X) := cofinal_color (fun z => f (a,b,z)) hC
  choose c2 hc2 using h2
  have h1 (a : X) := cofinal_color (c2 a) hC
  choose c1 hc1 using h1
  obtain ⟨c0, hc0⟩ := cofinal_color c1 hC
  obtain ⟨a0, _, ha0⟩ := hc0 x0
  obtain ⟨a1, ha01, ha1⟩ := hc1 a0 a0
  obtain ⟨b0, hb0, hb0c⟩ := hc0 a1
  obtain ⟨a2, ha2, ha2c⟩ := hc2 a0 a1 b0
  obtain ⟨b1, hb1, hb1c⟩ := hc1 b0 a2
  obtain ⟨b2, _, hb2c⟩ := hc2 b0 b1 b1
  refine ⟨(a0,a1,a2), (b0,b1,b2), Or.inl ?_, ?_⟩
  · exact ⟨ha01.trans hb0, hb0, ha2, hb1⟩
  · exact (ha2c.trans (ha1.trans ha0)).trans (hb2c.trans (hb1c.trans hb0c)).symm

/-- No union of fewer than cof(X) independent sets covers the triple graph. -/
theorem exists_outside_small_union (x0 : X) {J : Type}
    (F : J → Set (Triple X)) (hJ : #J < Order.cof X)
    (hI : ∀ j, Independent (F j)) :
    ∃ p : Triple X, ∀ j, p ∉ F j := by
  classical
  by_contra! hn
  choose f hf using hn
  obtain ⟨p, q, hpq, he⟩ := edge_of_coloring x0 f hJ
  have hq : q ∈ F (f p) := by rw [he]; exact hf q
  exact hI (f p) p (hf p) q hq hpq

end Local

section Scheduling

variable {A : Type}

abbrev Earlier (index : A ↪ Vtx) (β : Vtx) :=
  {a : A // index a < β}

theorem mk_earlier_le (index : A ↪ Vtx) (β : Vtx) :
    #(Earlier index β) ≤ ℵ_ ω := by
  have h : #(Earlier index β) ≤ #(Iio β) :=
    mk_le_of_injective (f := fun a : Earlier index β => (⟨index a.1, a.2⟩ : Iio β))
      (fun a b he => Subtype.ext (index.injective (congrArg Subtype.val he)))
  refine h.trans (Order.lt_succ_iff.mp ?_)
  rw [succ_aleph_omega]
  exact mk_Iio_toType_lt β

noncomputable def earlierSlot (index : A ↪ Vtx) (β : Vtx) : Earlier index β ↪ Slot :=
  ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact mk_earlier_le index β)).some

abbrev Active (index : A ↪ Vtx) (β : Vtx) (n : ℕ) :=
  {a : Earlier index β // earlierSlot index β a < cut n}

theorem mk_active_le (index : A ↪ Vtx) (β : Vtx) (n : ℕ) :
    #(Active index β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective
    (f := fun a : Active index β n => (⟨earlierSlot index β a.1, a.2⟩ : Iio (cut n)))
    (fun a b h => Subtype.ext ((earlierSlot index β).injective (congrArg Subtype.val h)))

theorem cut_strictMono : StrictMono cut := by
  have h (n : ℕ) : typein (α := Slot) (· < ·) (cut n) =
      (ℵ_ (n : Ordinal) : Cardinal.{0}).ord := by
    rw [cut, typein_enum]
  intro m n hmn
  rw [← typein_lt_typein (α := Slot) (· < ·), h, h, ord_lt_ord, aleph_lt_aleph]
  exact_mod_cast hmn

theorem exists_later (Y : Set Vtx) (hY : #Y = ℵ_ (ω + 1)) (t : Vtx) :
    ∃ β ∈ Y, t < β := by
  by_contra! hh
  have hle : #Y ≤ #(Iic t) := mk_le_mk_of_subset fun y hy => hh y hy
  have hlt : #(Iic t) < ℵ_ (ω + 1) := by
    have h := mk_Iic_lt t (by rw [mk_Vtx, type_toType])
      (by rw [mk_Vtx]; exact aleph0_le_aleph _)
    rwa [mk_Vtx] at h
  rw [hY] at hle
  exact (not_le_of_gt hlt) hle

end Scheduling

/-- An infinitely-often slalom cover of sequences of independent sets
suffices. The slaloms need not contain only independent sets: non-independent
entries are discarded at the stage at which the row is selected. -/
theorem negative_of_independent_slaloms (X : ℕ → Type)
    [∀ n, LinearOrder (X n)] (x0 : ∀ n, X n)
    (μ : ℕ → Cardinal.{0})
    (hμ : ∀ n : ℕ, ℵ_ (n : Ordinal) ≤ μ n)
    (hX : ∀ n, μ n < Order.cof (X n))
    (A : Type) (F : A → ∀ n, Set (Set (Triple (X n))))
    (hA : #A ≤ ℵ_ (ω + 1))
    (hsmall : ∀ a n, #(F a n) ≤ μ n)
    (hcov : ∀ D : ∀ n, Set (Triple (X n)), (∀ n, Independent (D n)) →
      ∃ a : A, ∀ N : ℕ, ∃ n, N ≤ n ∧ D n ∈ F a n) :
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
    exact hr β n k (D n) hcap (hD n) ⟨β, hβ, rfl⟩

end Erdos1168.RadoReduction

#print axioms Erdos1168.RadoReduction.no_triangle
#print axioms Erdos1168.RadoReduction.edge_of_coloring
#print axioms Erdos1168.RadoReduction.negative_of_independent_slaloms
