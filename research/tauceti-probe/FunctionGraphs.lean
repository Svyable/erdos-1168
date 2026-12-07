module

public import BooleanDecisions
public import TauCeti.SetTheory.Forcing.BName.Mixing

/-!
# Boolean-valued function graphs on canonical ground domains

Use a single Boolean-weighted name for a graph. Evaluate membership of
canonical ordered pairs, not a hypothesized external evaluation operation.
The explicit local totality and functionality hypotheses are the bounded
ground-coordinate function conditions. We do not claim a ZFC truth lemma.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open Erdos1168TauCetiProbe Erdos1168Easton Erdos1168Boolean

universe u v

namespace Erdos1168Function

variable {I X P Q : Type u} [Preorder P] [Preorder Q]
variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Kuratowski ordered pair at the pre-set level. -/
def pairCode (a b : PSet.{u}) : PSet.{u} := {{a}, {a,b}}

/-- The Boolean membership matrix of a single graph name. -/
def graphVal (f : BName.{v,u} B) (dom : I → PSet.{u}) (cod : X → PSet.{u})
    (i : I) (x : X) : B :=
  BName.memVal ((pairCode (dom i) (cod x)).toBName) f

/-- Localize the matrix to the truth value on which the graph is a
function. No hypothesis about its behavior outside that value. -/
def LocalFunction (b : B) (M : I → X → B) : Prop :=
  (∀ i, b ≤ ⨆ x, M i x) ∧
    ∀ i x y, x ≠ y → b ⊓ M i x ⊓ M i y = ⊥

/-- Extract an actual name for a coordinate by mixing canonical values
along its localized membership coefficients. -/
def coordinateName (b : B) (M : I → X → B) (cod : X → PSet.{u})
    (i : I) : BName.{v,u} B :=
  BName.mix (fun x => b ⊓ M i x) (fun x => (cod x).toBName)

theorem coordinate_agrees (b : B) (M : I → X → B)
    (h : LocalFunction b M) (cod : X → PSet.{u}) (i : I) (x : X) :
    b ⊓ M i x ≤ BName.eqVal (coordinateName b M cod i) (cod x).toBName := by
  apply BName.le_eqVal_mix
  intro y z
  by_cases he : y = z
  · subst z
    rw [BName.eqVal_self]
    exact le_top
  · have hz : (b ⊓ M i y) ⊓ (b ⊓ M i z) = ⊥ := by
      calc
        (b ⊓ M i y) ⊓ (b ⊓ M i z) ≤ b ⊓ M i y ⊓ M i z :=
          le_inf inf_le_left (inf_le_right.trans inf_le_right)
        _ = ⊥ := h.2 i y z he
      |>.antisymm bot_le
    rw [hz]
    exact bot_le

/-- The extracted coordinate is locally a member of the coded ground
codomain. Totality is used precisely in this step. -/
theorem coordinate_mem (b : B) (M : I → X → B)
    (h : LocalFunction b M) (cod : X → PSet.{u}) (i : I) :
    b ≤ BName.memVal (coordinateName b M cod i) ((PSet.mk X cod).toBName) := by
  rw [PSet.toBName_mk, BName.memVal_mk]
  simp only [top_inf_eq]
  calc
    b = b ⊓ (⨆ x, M i x) := (inf_eq_left.mpr (h.1 i)).symm
    _ = ⨆ x, b ⊓ M i x := inf_iSup_eq _ _
    _ ≤ ⨆ x, BName.eqVal (coordinateName b M cod i) (cod x).toBName :=
      iSup_mono (coordinate_agrees b M h cod i)

/-- Locally the coordinate name has precisely the graph's values.
The reverse implication uses totality and functionality through the
mixing coefficients, plus inequivalence of distinct ground codes. -/
theorem coordinate_exact (b : B) (M : I → X → B)
    (h : LocalFunction b M) (cod : X → PSet.{u})
    (hc : ∀ x y, (cod x).Equiv (cod y) → x = y) (i : I) (x : X) :
    b ⊓ BName.eqVal (coordinateName b M cod i) (cod x).toBName =
      b ⊓ M i x := by
  let t := coordinateName b M cod i
  let a : B := BName.eqVal t (cod x).toBName
  have hb : b = ⨆ y, b ⊓ M i y := by
    rw [← inf_iSup_eq, inf_eq_left.mpr (h.1 i)]
  have hzero (y : X) (hy : y ≠ x) : (b ⊓ M i y) ⊓ a = ⊥ := by
    apply le_bot_iff.mp
    have h1 : b ⊓ M i y ≤ BName.eqVal (cod y).toBName t := by
      rw [BName.eqVal_comm]
      exact coordinate_agrees b M h cod i y
    have h2 := (inf_le_inf_right a h1).trans
      (BName.eqVal_trans (cod y).toBName t (cod x).toBName)
    rw [BName.eqVal_toBName_of_not_equiv (fun he => hy (hc y x he))] at h2
    exact h2
  change b ⊓ a = b ⊓ M i x
  apply le_antisymm
  · calc
      b ⊓ a = (⨆ y, b ⊓ M i y) ⊓ a := congrArg (fun z => z ⊓ a) hb
      _ = ⨆ y, (b ⊓ M i y) ⊓ a := iSup_inf_eq _ _
      _ ≤ b ⊓ M i x := by
        apply iSup_le
        intro y
        by_cases hy : y = x
        · subst y
          exact inf_le_left
        · rw [hzero y hy]
          exact bot_le
  · exact le_inf inf_le_left (coordinate_agrees b M h cod i x)

/-- A single graph name cannot have unbounded range in a ground order
of cofinality > μ once its canonical-coordinate matrix is locally a
function. This is a pure-tail strengthening of the original condition.
The conclusion speaks directly about graph-membership truth values. -/
theorem graph_range_bounded [LinearOrder X]
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hcof : μ < Order.cof X)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (f : BName.{v,u} B)
    (dom : I → PSet.{u}) (cod : X → PSet.{u})
    (hc : ∀ x y, (cod x).Equiv (cod y) → x = y)
    (p : P) (q : Q)
    (h : LocalFunction (e (p,q)) (graphVal f dom cod)) :
    ∃ q' ≤ q, ∃ z : X, ∀ i x, z ≤ x →
      e (p,q') ⊓ graphVal f dom cod i x = ⊥ := by
  let b := e (p,q)
  let M := graphVal f dom cod
  let t (i : I) := coordinateName b M cod i
  obtain ⟨q',hq',hn⟩ := product_range_not_cofinal μ hμ hI hcof hP hQ
    (fun i => decides e cod (t i))
    (fun i => decides_consistent e cod hc (t i)) p q
  have hnot : ¬ ∀ z : X, ∃ x ∈ ⋃ i : I, values (decides e cod (t i)) p q', z ≤ x :=
    hn
  push Not at hnot
  obtain ⟨z,hz⟩ := hnot
  refine ⟨q',hq',z,?_⟩
  intro i x hzx
  have hle : e (p,q') ≤ b :=
    OrderHomClass.mono e (show (p,q') ≤ (p,q) from ⟨le_rfl,hq'⟩)
  have hmeet : e (p,q') ⊓ M i x ≤
      e (p,q') ⊓ BName.eqVal (t i) (cod x).toBName :=
    le_inf inf_le_left ((le_inf (inf_le_left.trans hle) inf_le_right).trans
      (coordinate_agrees b M h cod i x))
  by_contra hne
  have hne' : e (p,q') ⊓ BName.eqVal (t i) (cod x).toBName ≠ ⊥ := by
    intro hz'
    exact hne (le_bot_iff.mp (hmeet.trans_eq hz'))
  have hx := (possible_iff_inf_ne_bot e cod (t i) p q' x).mpr hne'
  exact (not_le_of_gt (hz x (mem_iUnion.mpr ⟨i,hx⟩))) hzx

/-- Cofinality of the graph, expressed as the requirement that for every
ground threshold z there is some ground pair (i,x) with x≥z in the graph.
No nonzero condition satisfying LocalFunction can force this property. -/
theorem no_cofinal_graph [LinearOrder X]
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hcof : μ < Order.cof X)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (f : BName.{v,u} B)
    (dom : I → PSet.{u}) (cod : X → PSet.{u})
    (hc : ∀ x y, (cod x).Equiv (cod y) → x = y)
    (p : P) (q : Q)
    (h : LocalFunction (e (p,q)) (graphVal f dom cod)) :
    ¬ ∀ z : X, e (p,q) ≤ ⨆ i : I, ⨆ x : {x : X // z ≤ x},
      graphVal f dom cod i x.1 := by
  intro hunbounded
  obtain ⟨q',hq',z,hz⟩ := graph_range_bounded μ hμ hI hcof hP hQ e f dom cod hc p q h
  let b' := e (p,q')
  have hle : b' ≤ e (p,q) :=
    OrderHomClass.mono e (show (p,q') ≤ (p,q) from ⟨le_rfl,hq'⟩)
  have hzero : b' ⊓ (⨆ i : I, ⨆ x : {x : X // z ≤ x}, graphVal f dom cod i x.1) = ⊥ := by
    simp only [inf_iSup_eq]
    exact iSup_eq_bot.mpr (fun i => iSup_eq_bot.mpr (fun x => hz i x.1 x.2))
  rw [inf_eq_left.mpr (hle.trans (hunbounded z))] at hzero
  exact e.ne_bot (p,q') hzero

end Erdos1168Function

#print axioms Erdos1168Function.coordinate_agrees
#print axioms Erdos1168Function.coordinate_mem
#print axioms Erdos1168Function.coordinate_exact
#print axioms Erdos1168Function.graph_range_bounded
#print axioms Erdos1168Function.no_cofinal_graph
