module

public import Erdos1218.RadoReduction

/-! # Rowwise free-box cover criterion

The local graphs need not be Erdős–Rado graphs. A small subfamily of
envelopes may cover an independent box row by row, with a possibly
different envelope label for each row. No single label need contain
the entire box at infinitely many coordinates. -/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.RadoReduction

namespace Erdos1168.RowwiseBoxCover

/-- Independent coordinate box for an arbitrary family of local graphs. -/
def IndependentBox (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (D : ∀ n, Set (X n)) : Prop :=
  ∀ n x, x ∈ D n → ∀ y, y ∈ D n → ¬ adj n x y

/-- A proposed envelope is hit at arbitrarily late coordinates. -/
def WeakHit {X : ℕ → Type} (H : ∀ n, Set (X n)) (f : ∀ n, X n) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ f n ∈ H n


/-- Every set of at most ℵ_ω labels has a strict bound on its image
in the initial ordinal of ℵ_(ω+1). -/
private theorem bounded_labels {A : Type} (index : A ↪ Vtx)
    (B : Set A) (hB : #B ≤ ℵ_ ω) :
    ∃ t : Vtx, ∀ a ∈ B, index a < t := by
  classical
  let S : Set Vtx := index '' B
  have hS : #S ≤ ℵ_ ω := mk_image_le.trans hB
  have hbound : ∃ t : Vtx, ∀ s ∈ S, s < t := by
    by_contra! hn
    have hcof : IsCofinal S := fun t => by
      obtain ⟨s, hs, hts⟩ := hn t
      exact ⟨s, hs, hts⟩
    have hc := Order.cof_le hcof
    rw [Ordinal.cof_toType, ← succ_aleph_omega,
      (isRegular_succ (aleph0_le_aleph ω)).cof_ord] at hc
    exact (not_le_of_gt (Order.lt_succ _)) (hc.trans hS)
  obtain ⟨t, ht⟩ := hbound
  exact ⟨t, fun a ha => ht (index a) ⟨a, ha, rfl⟩⟩

/-- Abstract graph transfer with row-dependent weak-capture labels. -/
theorem negative_of_rowwise_box_cover (X : ℕ → Type)
    (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (A : Type) (H : A → ∀ n, Set (X n)) (hA : #A ≤ ℵ_ (ω + 1))
    (havoid : ∀ (n : ℕ) (B : Set A), #B ≤ ℵ_ (n : Ordinal) →
      ∃ x : X n, ∀ a ∈ B, x ∉ H a n)
    (hcover : ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
      ∃ B : Set A, #B ≤ ℵ_ ω ∧
        ∀ f : (∀ n, X n), (∀ n, f n ∈ D n) →
          ∃ a ∈ B, WeakHit (H a) f) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  have hA' : #A ≤ #Vtx := by rw [mk_Vtx]; exact hA
  obtain ⟨index⟩ := (Cardinal.le_def _ _).mp hA'
  have hrow (β : Vtx) (n : ℕ) :
      ∃ x : X n, ∀ a : Active index β n, x ∉ H a.1.1 n := by
    let B : Set A := range (fun a : Active index β n => a.1.1)
    have hB : #B ≤ ℵ_ (n : Ordinal) := mk_range_le.trans (mk_active_le index β n)
    obtain ⟨x, hx⟩ := havoid n B hB
    exact ⟨x, fun a => hx a.1.1 (mem_range_self a)⟩
  choose row hr using hrow
  let edge (n : ℕ) : Sym2 Vtx → Prop :=
    Sym2.lift ⟨fun x y => adj n (row x n) (row y n),
      fun x y => propext (hsym n (row x n) (row y n))⟩
  have he (n : ℕ) (x y : Vtx) :
      edge n s(x,y) ↔ adj n (row x n) (row y n) := Iff.rfl
  apply Erdos1168.CoordinateCollision.negative_of_cover (ℵ_ (ω + 1)) edge
  · intro n x y z _ _ _ h₁ h₂ h₃
    exact htri n _ _ _ ((he n x y).mp h₁) ((he n x z).mp h₂) ((he n y z).mp h₃)
  · intro Y hY
    by_contra! hn
    let D (n : ℕ) : Set (X n) := {x | ∃ β ∈ Y, row β n = x}
    have hD : IndependentBox X adj D := by
      intro n p hp q hq hpq
      obtain ⟨β, hβ, rfl⟩ := hp
      obtain ⟨γ, hγ, rfl⟩ := hq
      by_cases h : β = γ
      · subst γ
        exact hirr n _ hpq
      · exact hn n β hβ γ hγ h ((he n β γ).mpr hpq)
    obtain ⟨B, hB, hcov⟩ := hcover D hD
    obtain ⟨t, ht⟩ := bounded_labels index B hB
    obtain ⟨β, hβ, htβ⟩ := exists_later Y hY t
    obtain ⟨a, ha, hhit⟩ := hcov (row β) (fun n => ⟨β, hβ, rfl⟩)
    let j : Earlier index β := ⟨a, (ht a ha).trans htβ⟩
    obtain ⟨m, hm⟩ := exists_lt_cut (earlierSlot index β j)
    obtain ⟨n, hmn, hcap⟩ := hhit m
    have hj : earlierSlot index β j < cut n :=
      hm.trans_le (cut_strictMono.monotone hmn)
    exact hr β n ⟨j, hj⟩ hcap

end Erdos1168.RowwiseBoxCover

#print axioms Erdos1168.RowwiseBoxCover.negative_of_rowwise_box_cover
