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
  exact ⟨⟨U, hfun, hU⟩, fun i => (le_iff_graph _ _).mpr (subset_iUnion (fun j : I => (f j).graph) i)⟩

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
  have hn : ¬ ∀ x b c, (x,b) ∈ p.graph → (x,c) ∈ q.graph → b = c :=
    fun hc => h ((compatible_iff hκ p q).mpr hc)
  push Not at hn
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
  let J := (#A).ord.ToType
  have hJ : #J = #A := mk_ord_toType _
  let e : J ≃ A := (Cardinal.eq.mp hJ).some
  have hw (s : Fin 2 ↪o J) : Nonempty (Clash (e (s 0)).1 (e (s 1)).1) := by
    apply exists_clash hκ
    exact hA _ (e (s 0)).2 _ (e (s 1)).2
      (fun heq => (by decide : (0 : Fin 2) ≠ 1) (s.injective (e.injective (Subtype.ext heq))))
  let w (s : Fin 2 ↪o J) := (hw s).some
  let color (s : Fin 2 ↪o J) : L × L × Bool :=
    clashCode (lab (e (s 0))) (lab (e (s 1))) (w s)
  have hc : #(L × L × Bool) ≤ μ := by
    have hb : (2 : Cardinal.{u}) ≤ μ := (by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hμ
    calc
      #(L × L × Bool) = μ * (μ * 2) := by simp [mk_prod, hl, mk_bool]
      _ ≤ μ * (μ * μ) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)
      _ = μ := by rw [mul_eq_self hμ, mul_eq_self hμ]
  have hr : PartitionRel (Order.succ (2 ^ μ)) (Order.succ μ) 2 μ := by
    simpa using (Cardinal.erdos_rado hμ 1)
  have hr' := hr.mono (Order.succ_le_iff.mpr hbig) le_rfl le_rfl
  obtain ⟨H, hH, hhom⟩ := partitionRel_def.mp hr' J _ hJ hc color
  have : Infinite H := aleph0_le_mk_iff.mp (hμ.trans ((Order.le_succ μ).trans hH))
  obtain ⟨t⟩ := nonempty_orderEmbedding_of_finite_infinite (Fin 3) H
  let T : Fin 3 ↪o J := t.trans (OrderEmbedding.subtype _)
  let s01 : Fin 2 ↪o J := (Fin.succAboveOrderEmb (2 : Fin 3)).trans T
  let s02 : Fin 2 ↪o A := (Fin.succAboveOrderEmb (1 : Fin 3)).trans T
  let s12 : Fin 2 ↪o A := (Fin.succAboveOrderEmb (0 : Fin 3)).trans T
  have hm (s : Fin 2 ↪o Fin 3) (k : Fin 2) : (s.trans T) k ∈ H := (t (s k)).2
  have h₁ := TauCeti.isHomogeneousOn_def.mp hhom s01 s02 (hm _) (hm _)
  have h₂ := TauCeti.isHomogeneousOn_def.mp hhom s02 s12 (hm _) (hm _)
  exact no_homogeneous_clashes (lab (e (T 0))) (lab (e (T 1))) (lab (e (T 2)))
    (w s01) (w s02) (w s12) h₁ h₂

/-- In particular Add(μ⁺, X) has the (2^μ)⁺ chain condition, with
no restriction on X. Under local GCH this is the μ⁺⁺ chain condition. -/
theorem successor_antichain_bound {X : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) :
    AntichainBound (Condition X (Order.succ μ)) (2 ^ μ) :=
  antichain_bound_of_small_graphs (hμ.trans (Order.le_succ _)) hμ
    (fun p => Order.lt_succ_iff.mp p.small)

/-- An antichain bound transfers along any map that reflects
compatibility. The map need not be globally injective. -/
theorem antichainBound_pullback {P Q : Type u} [Preorder P] [Preorder Q]
    {ν : Cardinal.{u}} (f : P → Q)
    (href : ∀ p q, (∃ r : Q, r ≤ f p ∧ r ≤ f q) →
      ∃ r : P, r ≤ p ∧ r ≤ q) (h : AntichainBound Q ν) :
    AntichainBound P ν := by
  classical
  intro A hA
  let B := f '' A
  have hB : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ¬ ∃ r : Q, r ≤ a ∧ r ≤ b := by
    rintro a ⟨p, hp, rfl⟩ b ⟨q, hq, rfl⟩ hne hr
    exact hA p hp q hq (fun he => hne (congrArg f he)) (href p q hr)
  have hle : #A ≤ #B := by
    apply mk_le_of_injective (f := fun p : A =>
      (⟨f p.1, ⟨p.1, p.2, rfl⟩⟩ : B))
    intro p q he
    have hf : f p.1 = f q.1 := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact hA p.1 p.2 q.1 q.2 hn
      (href p.1 q.1 ⟨f p.1, le_rfl, le_of_eq hf⟩)
  exact hle.trans (h B hB)

/-- Encode a full-support tuple as one functional graph on the disjoint
union of its site types. The sum of local graph cardinalities is ≤ μ
when the index size and all local graph cardinalities are ≤ μ. -/
noncomputable def flatten {I : Type u} (X : I → Type u) (κ : I → Cardinal.{u})
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hκ : ∀ i, κ i ≤ Order.succ μ)
    (p : ∀ i, Condition (X i) (κ i)) :
    Condition (Σ i, X i) (Order.succ μ) := by
  let U : Set ((Σ i, X i) × Bool) :=
    {z | (z.1.2,z.2) ∈ (p z.1.1).graph}
  let pack (z : Σ i, (p i).graph) : U :=
    ⟨(⟨z.1,z.2.1.1⟩, z.2.1.2), z.2.2⟩
  have hsurj : Function.Surjective pack := by
    rintro ⟨⟨⟨i,x⟩,b⟩,hz⟩
    exact ⟨⟨i,⟨(x,b),hz⟩⟩,rfl⟩
  have hlocal (i : I) : #(p i).graph ≤ μ :=
    Order.lt_succ_iff.mp ((p i).small.trans_le (hκ i))
  have hsum : #(Σ i, (p i).graph) ≤ #I * μ := by
    rw [mk_sigma]
    simpa only [sum_const'] using
      (sum_le_sum (fun i : I => #(p i).graph) (fun _ => μ) hlocal)
  have hU : #U ≤ μ := (mk_le_of_surjective hsurj).trans
    (hsum.trans ((mul_le_mul' hI le_rfl).trans (mul_eq_self hμ).le))
  refine ⟨U, ?_, Order.lt_succ_iff.mpr hU⟩
  intro x b c hb hc
  exact (p x.1).functional x.2 b c hb hc

/-- A common extension of flattened graphs yields coordinatewise common
extensions, provided each local cardinal cutoff is infinite. -/
theorem flatten_reflects_compatible {I : Type u} (X : I → Type u)
    (κ : I → Cardinal.{u}) (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ)
    (hI : #I ≤ μ) (hκ : ∀ i, κ i ≤ Order.succ μ)
    (hinf : ∀ i, ℵ₀ ≤ κ i) (p q : ∀ i, Condition (X i) (κ i))
    (h : ∃ r, r ≤ flatten X κ μ hμ hI hκ p ∧
      r ≤ flatten X κ μ hμ hI hκ q) :
    ∃ r : (∀ i, Condition (X i) (κ i)), r ≤ p ∧ r ≤ q := by
  classical
  have hc := (compatible_iff (hμ.trans (Order.le_succ _)) _ _).mp h
  have hcoord (i : I) : ∃ r : Condition (X i) (κ i),
      r ≤ p i ∧ r ≤ q i := by
    apply (compatible_iff (hinf i) _ _).mpr
    intro x b c hb hc'
    exact hc ⟨i,x⟩ b c hb hc'
  choose r hr using hcoord
  exact ⟨r, fun i => (hr i).1, fun i => (hr i).2⟩

/-- A full-support product indexed by at most μ coordinates, each with
infinite cutoff at most μ⁺, has antichains of size at most 2^μ. No
bound on the number of possible sites at any coordinate is required. -/
theorem full_product_antichain_bound {I : Type u} (X : I → Type u)
    (κ : I → Cardinal.{u}) (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ)
    (hI : #I ≤ μ) (hκ : ∀ i, κ i ≤ Order.succ μ)
    (hinf : ∀ i, ℵ₀ ≤ κ i) :
    AntichainBound (∀ i, Condition (X i) (κ i)) (2 ^ μ) :=
  antichainBound_pullback (flatten X κ μ hμ hI hκ)
    (flatten_reflects_compatible X κ μ hμ hI hκ hinf)
    (successor_antichain_bound hμ)

end Erdos1168Cohen

#print axioms Erdos1168Cohen.ltClosed
#print axioms Erdos1168Cohen.ltDistributive
#print axioms Erdos1168Cohen.compatible_iff
#print axioms Erdos1168Cohen.no_homogeneous_clashes
#print axioms Erdos1168Cohen.antichain_bound_of_small_graphs
#print axioms Erdos1168Cohen.successor_antichain_bound

#print axioms Erdos1168Cohen.antichainBound_pullback
#print axioms Erdos1168Cohen.flatten_reflects_compatible
#print axioms Erdos1168Cohen.full_product_antichain_bound
