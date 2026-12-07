module

public import Probe
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Finset.Sort

/-!
# Generalized Cohen conditions

Conditions are small functional graphs; reverse inclusion is strengthening.
The closure proof uses regularity only for the union cardinal bound.
The chain-condition proof uses Tau Ceti's finite-exponent Erdős–Rado
theorem, rather than a separate generalized delta-system lemma.
-/

public section

open Cardinal Ordinal Set TauCeti.Forcing
open Erdos1168TauCetiProbe

universe u

namespace Erdos1168Cohen

structure Condition (X : Type u) (κ : Cardinal.{u}) where
  graph : Set (X × Bool)
  functional : ∀ x b c, (x,b) ∈ graph → (x,c) ∈ graph → b = c
  small : #graph < κ

instance {X : Type u} {κ : Cardinal.{u}} : Preorder (Condition X κ) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hpq hqr := hqr.trans hpq

theorem le_iff_graph {X : Type u} {κ : Cardinal.{u}} (p q : Condition X κ) :
    p ≤ q ↔ q.graph ⊆ p.graph := Iff.rfl

/-- The union of a descending chain of fewer than κ conditions is a
condition, for regular κ. All universes here are deliberately equal. -/
theorem ltClosed {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsLtClosed κ (Condition X κ) := by
  classical
  apply isLtClosed_iff.mpr
  intro I _ _ _ hI f hf
  let U : Set (X × Bool) := ⋃ i : I, (f i).graph
  have hU : #U < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hI).2 (fun i => (f i).small)
  have hfun : ∀ x b c, (x,b) ∈ U → (x,c) ∈ U → b = c := by
    intro x b c hb hc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨j, hj⟩ := mem_iUnion.mp hc
    rcases le_total i j with hij | hji
    · exact (f j).functional x b c ((le_iff_graph _ _).mp (hf hij) hi) hj
    · exact (f i).functional x b c hi ((le_iff_graph _ _).mp (hf hji) hj)
  exact ⟨⟨U, hfun, hU⟩, fun i => (le_iff_graph _ _).mpr (subset_iUnion _ i)⟩

theorem ltDistributive {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsLtDistributive κ (Condition X κ) :=
  (ltClosed hκ).isLtDistributive

/-- Two conditions are compatible exactly when they have no conflicting
values. The forward direction needs no cardinal hypothesis. -/
theorem compatible_iff {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (p q : Condition X κ) :
    (∃ r : Condition X κ, r ≤ p ∧ r ≤ q) ↔
      ∀ x b c, (x,b) ∈ p.graph → (x,c) ∈ q.graph → b = c := by
  constructor
  · rintro ⟨r, hrp, hrq⟩ x b c hb hc
    exact r.functional x b c ((le_iff_graph _ _).mp hrp hb)
      ((le_iff_graph _ _).mp hrq hc)
  · intro h
    let U := p.graph ∪ q.graph
    have hU : #U < κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hκ p.small q.small)
    have hf : ∀ x b c, (x,b) ∈ U → (x,c) ∈ U → b = c := by
      intro x b c hb hc
      rcases hb with hb | hb <;> rcases hc with hc | hc
      · exact p.functional x b c hb hc
      · exact h x b c hb hc
      · exact (h x c b hc hb).symm
      · exact q.functional x b c hb hc
    exact ⟨⟨U, hf, hU⟩, (le_iff_graph _ _).mpr subset_union_left,
      (le_iff_graph _ _).mpr subset_union_right⟩

/-- A conflict witness carries two different values at one site. -/
structure Clash {X : Type u} {κ : Cardinal.{u}} (p q : Condition X κ) where
  site : X
  leftBit : Bool
  rightBit : Bool
  left_mem : (site,leftBit) ∈ p.graph
  right_mem : (site,rightBit) ∈ q.graph
  different : leftBit ≠ rightBit

theorem exists_clash {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (p q : Condition X κ) (h : ¬ ∃ r : Condition X κ, r ≤ p ∧ r ≤ q) :
    Nonempty (Clash p q) := by
  classical
  have hn := fun hc => h ((compatible_iff hκ p q).mpr hc)
  push_neg at hn
  obtain ⟨x,b,c,hb,hc,hne⟩ := hn
  exact ⟨⟨x,b,c,hb,hc,hne⟩⟩

/-- The label of a conflict: two graph-entry slots and its left bit. -/
def clashCode {X L : Type u} {κ : Cardinal.{u}} {p q : Condition X κ}
    (lp : p.graph ↪ L) (lq : q.graph ↪ L) (w : Clash p q) : L × L × Bool :=
  (lp ⟨(w.site,w.leftBit),w.left_mem⟩,
   lq ⟨(w.site,w.rightBit),w.right_mem⟩,w.leftBit)

/-- Three conflicts on ordered pairs cannot all have the same label.
The shared left slot in p and shared right slot in r force all sites
to coincide. The shared left bit then contradicts functionality of q. -/
theorem no_homogeneous_clashes {X L : Type u} {κ : Cardinal.{u}}
    {p q r : Condition X κ}
    (lp : p.graph ↪ L) (lq : q.graph ↪ L) (lr : r.graph ↪ L)
    (pq : Clash p q) (pr : Clash p r) (qr : Clash q r)
    (h₁ : clashCode lp lq pq = clashCode lp lr pr)
    (h₂ : clashCode lp lr pr = clashCode lq lr qr) : False := by
  have hleft := lp.injective (congrArg Prod.fst h₁)
  have hright := lr.injective (congrArg (fun x : L × L × Bool => x.2.1) h₂)
  have hs₁ : pq.site = pr.site := congrArg (fun x => x.1.1) hleft
  have hs₂ : pr.site = qr.site := congrArg (fun x => x.1.1) hright
  have hb : pq.leftBit = qr.leftBit :=
    congrArg (fun x : L × L × Bool => x.2.2) (h₁.trans h₂)
  have hm : (pq.site,qr.leftBit) ∈ q.graph := by
    rw [hs₁.trans hs₂]
    exact qr.left_mem
  exact pq.different (hb.trans (q.functional pq.site _ _ pq.right_mem hm).symm)

/-- An antichain of conditions of graph size at most μ has cardinal at
most 2^μ, uniformly in the ambient site type. This is the direct
Erdős–Rado proof of the generalized Cohen chain condition. -/
theorem antichain_bound_of_small_graphs {X : Type u} {κ μ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hμ : ℵ₀ ≤ μ)
    (hsmall : ∀ p : Condition X κ, #p.graph ≤ μ) :
    AntichainBound (Condition X κ) (2 ^ μ) := by
  classical
  intro A hA
  by_contra! hbig
  let L := μ.ord.ToType
  have hl : #L = μ := mk_ord_toType _
  have he (p : A) : Nonempty (p.1.graph ↪ L) :=
    (Cardinal.le_def _ _).mp (by rw [hl]; exact hsmall p.1)
  let lab (p : A) := (he p).some
  obtain ⟨_, _⟩ := exists_wellFoundedLT A
  have hw (s : Fin 2 ↪o A) : Nonempty (Clash (s 0).1 (s 1).1) := by
    apply exists_clash hκ
    exact hA _ (s 0).2 _ (s 1).2
      (fun heq => (by decide : (0 : Fin 2) ≠ 1) (s.injective (Subtype.ext heq)))
  let w (s : Fin 2 ↪o A) := (hw s).some
  let color (s : Fin 2 ↪o A) : L × L × Bool :=
    clashCode (lab (s 0)) (lab (s 1)) (w s)
  have hc : #(L × L × Bool) ≤ μ := by
    rw [mk_prod, mk_prod, hl]
    have hb : #Bool ≤ μ := (by simp : #Bool ≤ ℵ₀).trans hμ
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)).trans
      (by rw [mul_eq_self hμ, mul_eq_self hμ])
  have hr : PartitionRel (Order.succ (2 ^ μ)) (Order.succ μ) 2 μ := by
    simpa using (Cardinal.erdos_rado hμ 1)
  have hr' := hr.mono (Order.succ_le_iff.mpr hbig) le_rfl le_rfl
  obtain ⟨H, hH, hhom⟩ := partitionRel_def.mp hr' A _ rfl hc color
  letI : Infinite H := aleph0_le_mk_iff.mp (hμ.trans ((Order.le_succ μ).trans hH))
  obtain ⟨t⟩ := nonempty_orderEmbedding_of_finite_infinite (Fin 3) H
  let T : Fin 3 ↪o A := t.trans (OrderEmbedding.subtype _)
  let s01 : Fin 2 ↪o A := (Fin.succAboveOrderEmb (2 : Fin 3)).trans T
  let s02 : Fin 2 ↪o A := (Fin.succAboveOrderEmb (1 : Fin 3)).trans T
  let s12 : Fin 2 ↪o A := (Fin.succAboveOrderEmb (0 : Fin 3)).trans T
  have hm (s : Fin 2 ↪o Fin 3) (k : Fin 2) : (s.trans T) k ∈ H := (t (s k)).2
  have h₁ := TauCeti.isHomogeneousOn_def.mp hhom s01 s02 (hm _) (hm _)
  have h₂ := TauCeti.isHomogeneousOn_def.mp hhom s02 s12 (hm _) (hm _)
  exact no_homogeneous_clashes (lab (T 0)) (lab (T 1)) (lab (T 2))
    (w s01) (w s02) (w s12) h₁ h₂

/-- In particular Add(μ⁺, X) has the (2^μ)⁺ chain condition, with
no restriction on X. Under local GCH this is the μ⁺⁺ chain condition. -/
theorem successor_antichain_bound {X : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) :
    AntichainBound (Condition X (Order.succ μ)) (2 ^ μ) :=
  antichain_bound_of_small_graphs (hμ.trans (Order.le_succ _)) hμ
    (fun p => Order.lt_succ_iff.mp p.small)

end Erdos1168Cohen

#print axioms Erdos1168Cohen.ltClosed
#print axioms Erdos1168Cohen.ltDistributive
#print axioms Erdos1168Cohen.compatible_iff
#print axioms Erdos1168Cohen.no_homogeneous_clashes
#print axioms Erdos1168Cohen.antichain_bound_of_small_graphs
#print axioms Erdos1168Cohen.successor_antichain_bound
