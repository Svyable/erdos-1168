module

public import Easton
public import TauCeti.SetTheory.Forcing.BName.Check
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Direct Boolean matrix preservation and canonical ordinal codes

The Easton combinatorial lemma can be applied directly to a locally
single-valued Boolean matrix. This bypasses mixing and even eliminates
totality from the no-cofinality proof. Canonical ordinal and pair
membership give an explicit instance of the matrix theorem.
-/

@[expose] public section

open Cardinal Ordinal Set TauCeti.Forcing
open Erdos1168TauCetiProbe Erdos1168Easton

universe u v

namespace Erdos1168OrdinalMatrix

variable {I X P Q : Type u} [Preorder P] [Preorder Q]
variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Restrict the decisions to the starting condition, so that
local single-valuedness suffices for global consistency. -/
def matrixDecision (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q)
    (M : I → X → B) (i : I) (p : P) (q : Q) (x : X) : Prop :=
  p ≤ p₀ ∧ q ≤ q₀ ∧ e (p,q) ≤ M i x

theorem matrix_consistent (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q)
    (M : I → X → B)
    (hf : ∀ i x y, x ≠ y → e (p₀,q₀) ⊓ M i x ⊓ M i y = ⊥)
    (i : I) : Consistent (matrixDecision e p₀ q₀ M i) := by
  intro p q p' q' x y hx hy hp hq
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hq
  by_contra hne
  have h₁ : e (a,b) ≤ e (p₀,q₀) :=
    (OrderHomClass.mono e (show (a,b) ≤ (p,q) from ⟨ha,hb⟩)).trans
      (OrderHomClass.mono e (show (p,q) ≤ (p₀,q₀) from ⟨hx.1,hx.2.1⟩))
  have h₂ : e (a,b) ≤ M i x :=
    (OrderHomClass.mono e (show (a,b) ≤ (p,q) from ⟨ha,hb⟩)).trans hx.2.2
  have h₃ : e (a,b) ≤ M i y :=
    (OrderHomClass.mono e (show (a,b) ≤ (p',q') from ⟨ha',hb'⟩)).trans hy.2.2
  have hle := le_inf (le_inf h₁ h₂) h₃
  rw [hf i x y hne] at hle
  exact e.ne_bot (a,b) (le_bot_iff.mp hle)

/-- Below a pure-tail strengthening the actual matrix coefficient
meets the condition iff that value is a possible decision. -/
theorem matrix_possible_iff (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q)
    (M : I → X → B) (i : I) (q : Q) (hq : q ≤ q₀) (x : X) :
    x ∈ values (matrixDecision e p₀ q₀ M i) p₀ q ↔ e (p₀,q) ⊓ M i x ≠ ⊥ := by
  constructor
  · rintro ⟨a,ha,b,hb,_,_,hd⟩ hz
    have hle : e (a,b) ≤ e (p₀,q) ⊓ M i x :=
      le_inf (OrderHomClass.mono e (show (a,b) ≤ (p₀,q) from ⟨ha,hb⟩)) hd
    rw [hz] at hle
    exact e.ne_bot (a,b) (le_bot_iff.mp hle)
  · intro h
    obtain ⟨z,hz,hd⟩ := e.exists_le_apply_le_of_inf_ne_bot h
    exact ⟨z.1,hz.1,z.2,hz.2,hz.1,hz.2.trans hq,hd⟩

/-- Stronger than the graph decomposition route: no totality, no
extensional coding hypothesis, no mixing, and no name extraction. -/
theorem matrix_cover (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q) (M : I → X → B)
    (hf : ∀ i x y, x ≠ y → e (p₀,q₀) ⊓ M i x ⊓ M i y = ⊥) :
    ∃ q ≤ q₀, ∃ S : Set X, #S ≤ μ ∧
      ∀ i x, x ∉ S → e (p₀,q) ⊓ M i x = ⊥ := by
  obtain ⟨q,hq,hcard⟩ := product_range_bound μ hμ hI hP hQ
    (matrixDecision e p₀ q₀ M) (matrix_consistent e p₀ q₀ M hf) p₀ q₀
  let S : Set X := ⋃ i : I, values (matrixDecision e p₀ q₀ M i) p₀ q
  refine ⟨q,hq,S,hcard,fun i x hx => ?_⟩
  by_contra hn
  exact hx (mem_iUnion.mpr ⟨i,(matrix_possible_iff e p₀ q₀ M i q hq x).mpr hn⟩)

/-- A small locally single-valued matrix cannot be cofinal in a
ground order of larger cofinality. The cofinality predicate is
the explicit Boolean join over the ground pairs above each threshold. -/
theorem matrix_not_cofinal [LinearOrder X] (μ : Cardinal.{u})
    (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ) (hcof : μ < Order.cof X)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q) (M : I → X → B)
    (hf : ∀ i x y, x ≠ y → e (p₀,q₀) ⊓ M i x ⊓ M i y = ⊥) :
    ¬ ∀ z : X, e (p₀,q₀) ≤ ⨆ i : I, ⨆ x : {x : X // z ≤ x}, M i x.1 := by
  classical
  intro hcofinal
  obtain ⟨q,hq,S,hS,hzero⟩ := matrix_cover μ hμ hI hP hQ e p₀ q₀ M hf
  have hnc : ¬ IsCofinal S :=
    fun h => (not_le_of_gt hcof) ((Order.cof_le h).trans hS)
  have hnot : ¬ ∀ z : X, ∃ x ∈ S, z ≤ x := hnc
  obtain ⟨z,hz⟩ := not_forall.mp hnot
  have hm : e (p₀,q) ⊓ (⨆ i : I, ⨆ x : {x : X // z ≤ x}, M i x.1) = ⊥ := by
    simp only [inf_iSup_eq]
    exact iSup_eq_bot.mpr (fun i => iSup_eq_bot.mpr
      (fun x => hzero i x.1 (fun hx => hz ⟨x.1,hx,x.2⟩)))
  have hle : e (p₀,q) ≤ e (p₀,q₀) :=
    OrderHomClass.mono e (show (p₀,q) ≤ (p₀,q₀) from ⟨le_rfl,hq⟩)
  rw [inf_eq_left.mpr (hle.trans (hcofinal z))] at hm
  exact e.ne_bot (p₀,q) hm

/-- Ground ordinal codes are extensional-injective, via Mathlib's
rank theorem. ToType keeps the index in the correct universe. -/
noncomputable def ordinalCode (o : Ordinal.{u}) (i : o.ToType) : PSet.{u} :=
  (i.toOrd.1).toPSet

theorem ordinalCode_injective (o : Ordinal.{u}) (i j : o.ToType)
    (h : (ordinalCode o i).Equiv (ordinalCode o j)) : i = j := by
  have hr := PSet.rank_congr h
  change (i.toOrd.1).toPSet.rank = (j.toOrd.1).toPSet.rank at hr
  rw [Ordinal.rank_toPSet, Ordinal.rank_toPSet] at hr
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext hr)

/-- Membership of canonical ordinal codes is precisely strict order. -/
theorem ordinalCode_mem_iff (o : Ordinal.{u}) (i j : o.ToType) :
    ordinalCode o i ∈ ordinalCode o j ↔ i < j := by
  change (i.toOrd.1).toPSet ∈ (j.toOrd.1).toPSet ↔ i < j
  rw [Ordinal.mem_toPSet_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    have hr := PSet.rank_congr he
    rw [Ordinal.rank_toPSet, Ordinal.rank_toPSet] at hr
    apply (Ordinal.ToType.mk.symm.lt_iff_lt).mp
    change i.toOrd.1 < j.toOrd.1
    rw [hr]
    exact ha
  · intro h
    exact ⟨i.toOrd.1, Ordinal.ToType.mk.symm.strictMono h, PSet.Equiv.refl _⟩

/-- Canonical graph entries are actual Kuratowski pairs of pre-sets. -/
def ordinalPairCode (a b : PSet.{u}) : PSet.{u} := {{a},{a,b}}

noncomputable def ordinalGraphMatrix (f : BName.{v,u} B)
    (a b : Ordinal.{u}) (i : a.ToType) (x : b.ToType) : B :=
  BName.memVal ((ordinalPairCode (ordinalCode a i) (ordinalCode b x)).toBName) f

/-- Concrete no-cofinal-ordinal-graph statement. Cofinality and domain
size are those of the actual ground ordinal orders, not arbitrary
codes supplied by the caller. Only the bounded Boolean functionality
hypothesis remains; even totality is unnecessary. -/
theorem ordinal_graph_not_cofinal (a b : Ordinal.{u})
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (ha : a.card ≤ μ)
    (hb : μ < Order.cof b.ToType)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (p₀ : P) (q₀ : Q) (f : BName.{v,u} B)
    (hf : ∀ i x y, x ≠ y →
      e (p₀,q₀) ⊓ ordinalGraphMatrix f a b i x ⊓ ordinalGraphMatrix f a b i y = ⊥) :
    ¬ ∀ z : b.ToType, e (p₀,q₀) ≤
      ⨆ i : a.ToType, ⨆ x : {x : b.ToType // z ≤ x}, ordinalGraphMatrix f a b i x.1 :=
  matrix_not_cofinal μ hμ (by simpa only [mk_toType] using ha) hb hP hQ e p₀ q₀
    (ordinalGraphMatrix f a b) hf

end Erdos1168OrdinalMatrix

#print axioms Erdos1168OrdinalMatrix.matrix_consistent
#print axioms Erdos1168OrdinalMatrix.matrix_possible_iff
#print axioms Erdos1168OrdinalMatrix.matrix_cover
#print axioms Erdos1168OrdinalMatrix.matrix_not_cofinal
#print axioms Erdos1168OrdinalMatrix.ordinalCode_injective
#print axioms Erdos1168OrdinalMatrix.ordinalCode_mem_iff
#print axioms Erdos1168OrdinalMatrix.ordinal_graph_not_cofinal
