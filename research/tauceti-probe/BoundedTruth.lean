module

public import OrdinalMatrix
public import TauCeti.SetTheory.Forcing.BName.Truth

/-!
# Bounded quantifiers over canonical ground sets

An explicit reduction of bounded first-order Boolean truth to
ground-coordinate joins and meets. It works over any stated domain
of names containing the relevant canonical names. No claim that the
domain models ZFC is needed or made.
-/

@[expose] public section

open Set TauCeti.Forcing FirstOrder Language BoundedFormula

universe u v

namespace Erdos1168BoundedTruth

variable {B : Type v} [CompleteBooleanAlgebra B]
variable {X : Type u} (code : X → PSet.{u})
variable (D : Set (BName.{v,u} B))
variable (c : X → D)

/-- Membership in the ground set is the join of equality to its
canonical members, independently of the surrounding domain. -/
theorem ground_mem_join (z : BName.{v,u} B) :
    BName.memVal z ((PSet.mk X code).toBName) =
      ⨆ x, BName.eqVal z (code x).toBName := by
  rw [PSet.toBName_mk, BName.memVal_mk]
  simp

/-- The Boolean value of a bounded existential reduces to a join
over the canonical ground elements. Only equality-extensionality
of the predicate is required. -/
theorem ground_exists (hc : ∀ x, (c x).val = (code x).toBName)
    (F : D → B)
    (hF : ∀ d e : D, BName.eqVal d.val e.val ⊓ F d ≤ F e) :
    (⨆ d : D, BName.memVal d.val ((PSet.mk X code).toBName) ⊓ F d) =
      ⨆ x, F (c x) := by
  apply le_antisymm
  · apply iSup_le
    intro d
    rw [ground_mem_join, iSup_inf_eq]
    apply iSup_le
    intro x
    rw [← hc x]
    exact (hF d (c x)).trans (le_iSup (fun y => F (c y)) x)
  · apply iSup_le
    intro x
    apply le_iSup_of_le (c x)
    rw [ground_mem_join]
    have hm : (⨆ y, BName.eqVal (c x).val (code y).toBName) = ⊤ := by
      apply top_unique
      apply le_iSup_of_le x
      rw [← hc x, BName.eqVal_self]
    rw [hm, top_inf_eq]

/-- The Boolean value of a bounded universal reduces to a meet
over the same canonical ground elements. -/
theorem ground_forall (hc : ∀ x, (c x).val = (code x).toBName)
    (F : D → B)
    (hF : ∀ d e : D, BName.eqVal d.val e.val ⊓ F d ≤ F e) :
    (⨅ d : D, BName.memVal d.val ((PSet.mk X code).toBName) ⇨ F d) =
      ⨅ x, F (c x) := by
  apply le_antisymm
  · apply le_iInf
    intro x
    apply (iInf_le _ (c x)).trans
    rw [ground_mem_join]
    have hm : (⨆ y, BName.eqVal (c x).val (code y).toBName) = ⊤ := by
      apply top_unique
      apply le_iSup_of_le x
      rw [← hc x, BName.eqVal_self]
    rw [hm,top_himp]
  · apply le_iInf
    intro d
    apply le_himp_iff.mpr
    rw [ground_mem_join, inf_comm, iSup_inf_eq]
    apply iSup_le
    intro x
    rw [← hc x, BName.eqVal_comm d.val (c x).val]
    exact (inf_le_inf_left _ (iInf_le (fun y => F (c y)) x)).trans (hF (c x) d)

/-- Tau Ceti's actual formula truth satisfies the extensionality
hypothesis for the final bound variable. -/
theorem truth_last_ext {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α (n+1)) (a : α → D) (xs : Fin n → D)
    (d e : D) :
    BName.eqVal d.val e.val ⊓ BName.truth D φ a (Fin.snoc xs d) ≤
      BName.truth D φ a (Fin.snoc xs e) := by
  refine BName.inf_truth_le_truth φ (fun i => by rw [BName.eqVal_self]; exact le_top) ?_
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last, le_refl]
  | cast i => simp only [Fin.snoc_castSucc, BName.eqVal_self, le_top]

/-- Concrete formula-level bounded existential evaluation. -/
theorem truth_ground_exists {α : Type*} {n : ℕ}
    (hc : ∀ x, (c x).val = (code x).toBName)
    (φ : Language.set.BoundedFormula α (n+1)) (a : α → D) (xs : Fin n → D) :
    (⨆ d : D, BName.memVal d.val ((PSet.mk X code).toBName) ⊓
      BName.truth D φ a (Fin.snoc xs d)) =
      ⨆ x, BName.truth D φ a (Fin.snoc xs (c x)) :=
  ground_exists code D c hc _ (truth_last_ext D φ a xs)

/-- Concrete formula-level bounded universal evaluation. -/
theorem truth_ground_forall {α : Type*} {n : ℕ}
    (hc : ∀ x, (c x).val = (code x).toBName)
    (φ : Language.set.BoundedFormula α (n+1)) (a : α → D) (xs : Fin n → D) :
    (⨅ d : D, BName.memVal d.val ((PSet.mk X code).toBName) ⇨
      BName.truth D φ a (Fin.snoc xs d)) =
      ⨅ x, BName.truth D φ a (Fin.snoc xs (c x)) :=
  ground_forall code D c hc _ (truth_last_ext D φ a xs)

end Erdos1168BoundedTruth

#print axioms Erdos1168BoundedTruth.ground_mem_join
#print axioms Erdos1168BoundedTruth.ground_exists
#print axioms Erdos1168BoundedTruth.ground_forall
#print axioms Erdos1168BoundedTruth.truth_last_ext
#print axioms Erdos1168BoundedTruth.truth_ground_exists
#print axioms Erdos1168BoundedTruth.truth_ground_forall
