module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import TauCeti.SetTheory.Forcing.Distributive
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.PName
public import TauCeti.SetTheory.Cardinal.Partition.ErdosRado
public import TauCeti.SetTheory.Cardinal.Partition.Pigeonhole

/-!
# Downstream dependency probe
An isolated experiment, not imported by the existing Erdős 1168 library.
The two theorems test a useful full-support product closure step.
No assertion about generic extensions or the partition problem is made.
-/

public section

open TauCeti.Forcing Cardinal Set
universe u v w

namespace Erdos1168TauCetiProbe

theorem full_product_countablyClosed {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (h : ∀ i, IsCountablyClosed (P i)) :
    IsCountablyClosed (∀ i, P i) := by
  classical
  apply isCountablyClosed_iff.mpr
  intro f hf
  have hb (i : I) : ∃ q : P i, ∀ n : ℕ, q ≤ f n i :=
    isCountablyClosed_iff.mp (h i) (fun n => f n i)
      (fun _ _ hmn => hf hmn i)
  choose q hq using hb
  exact ⟨q, fun n i => hq i n⟩

theorem full_product_countablyDistributive {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (h : ∀ i, IsCountablyClosed (P i)) :
    IsCountablyDistributive (∀ i, P i) :=
  (full_product_countablyClosed P h).isCountablyDistributive

/-- Full support preserves closure at *any* cardinal, with no bound on
the size of the product index and no regularity hypothesis on κ. -/
theorem full_product_ltClosed {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (κ : Cardinal.{w})
    (h : ∀ i, IsLtClosed κ (P i)) : IsLtClosed κ (∀ i, P i) := by
  classical
  apply isLtClosed_iff.mpr
  intro J _ _ _ hJ f hf
  have hb (i : I) : ∃ q : P i, ∀ j : J, q ≤ f j i :=
    isLtClosed_iff.mp (h i) J hJ (fun j => f j i)
      (fun _ _ hjk => hf hjk i)
  choose q hq using hb
  exact ⟨q, fun j i => hq i j⟩

theorem full_product_ltDistributive {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (κ : Cardinal.{w})
    (h : ∀ i, IsLtClosed κ (P i)) : IsLtDistributive κ (∀ i, P i) :=
  (full_product_ltClosed P κ h).isLtDistributive

/-- Decision sets that are dense and downward closed admit simultaneous
decisions on every countable coordinate. This uses the actual Tau Ceti
distributivity interface, not an assumed generic extension theorem. -/
theorem simultaneous_decisions {P : Type u} [Preorder P] {X : ℕ → Type v}
    (h : IsCountablyDistributive P)
    (decides : (n : ℕ) → P → X n → Prop)
    (hdense : ∀ n p, ∃ q ≤ p, ∃ x, decides n q x)
    (hmono : ∀ n p q x, q ≤ p → decides n p x → decides n q x)
    (p : P) : ∃ q ≤ p, ∃ x : (n : ℕ) → X n, ∀ n, decides n q (x n) := by
  classical
  let D (n : ℕ) : Set P := {q | ∃ x, decides n q x}
  have hd (n : ℕ) : IsCoinitial (D n) := by
    intro p
    obtain ⟨q, hqp, x, hx⟩ := hdense n p
    exact ⟨q, ⟨x, hx⟩, hqp⟩
  have hl (n : ℕ) : IsLowerSet (D n) := by
    intro a b hba ha
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, hmono n a b x hba hx⟩
  obtain ⟨q, hq, hqp⟩ := isCountablyDistributive_iff.mp h D hd hl p
  have hx (n : ℕ) : ∃ x, decides n q x := Set.mem_iInter.mp hq n
  choose x hdec using hx
  exact ⟨q, hqp, x, hdec⟩

/-- Cardinal-parametric analogue of the countable-chain-condition
bound. Distinct members of an incompatible set have no common extension. -/
@[expose] def AntichainBound (P : Type u) [Preorder P] (μ : Cardinal.{u}) : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    ¬ ∃ r, r ≤ p ∧ r ≤ q) → Cardinal.mk A ≤ μ

/-- Compatible decisions for a fixed coordinate agree. The set of all
possible values below any condition is bounded by the antichain bound. -/
theorem possible_values_bound {P X : Type u} [Preorder P]
    (μ : Cardinal.{u}) (hcc : AntichainBound P μ)
    (decides : P → X → Prop)
    (hconsistent : ∀ p q x y, decides p x → decides q y →
      (∃ r, r ≤ p ∧ r ≤ q) → x = y)
    (p : P) :
    Cardinal.mk {x : X | ∃ q ≤ p, decides q x} ≤ μ := by
  classical
  let S : Set X := {x | ∃ q ≤ p, decides q x}
  have hchoose (x : S) : ∃ q : P, decides q x.1 := by
    obtain ⟨q, _, hq⟩ := x.2
    exact ⟨q, hq⟩
  choose pick hpick using hchoose
  let A : Set P := Set.range pick
  have hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ¬ ∃ r, r ≤ a ∧ r ≤ b := by
    intro a ha b hb hab hc
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    have he : x = y := Subtype.ext (hconsistent _ _ _ _ (hpick x) (hpick y) hc)
    exact hab (congrArg pick he)
  have hinj : Function.Injective pick := by
    intro x y he
    apply Subtype.ext
    exact hconsistent _ _ _ _ (hpick x) (hpick y) ⟨pick x, le_rfl, le_of_eq he⟩
  have hle : Cardinal.mk S ≤ Cardinal.mk A :=
    Cardinal.mk_le_of_injective
      (f := fun x : S => (⟨pick x, ⟨x, rfl⟩⟩ : A))
      (fun x y he => hinj (congrArg Subtype.val he))
  exact hle.trans (hcc A hA)

/-- A family of at most μ coordinates, each with at most μ possible
values, has at most μ possible values in total. This is the ground-set
covering step in the usual chain-condition preservation argument. -/
theorem possible_range_bound {P X I : Type u} [Preorder P]
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hcc : AntichainBound P μ) (decides : I → P → X → Prop)
    (hconsistent : ∀ i p q x y, decides i p x → decides i q y →
      (∃ r, r ≤ p ∧ r ≤ q) → x = y) (p : P) :
    #(⋃ i : I, {x : X | ∃ q ≤ p, decides i q x}) ≤ μ := by
  have h (i : I) : #{x : X | ∃ q ≤ p, decides i q x} ≤ μ :=
    possible_values_bound μ hcc (decides i) (hconsistent i) p
  have hu : #(⋃ i : I, {x : X | ∃ q ≤ p, decides i q x}) ≤ #I * μ :=
    mk_iUnion_le_sum_mk.trans (by
      simpa only [sum_const'] using
        (sum_le_sum (fun i : I => #{x : X | ∃ q ≤ p, decides i q x}) (fun _ => μ) h))
  exact hu.trans ((mul_le_mul' hI le_rfl).trans (mul_eq_self hμ).le)

/-- If the value order has cofinality above μ, a μ-bounded
antichain condition prevents every such decision range from being cofinal.
This is conditional on the decision interface; no generic-model semantics
or cardinal preservation is silently assumed. -/
theorem possible_range_not_cofinal {P X I : Type u} [Preorder P] [LinearOrder X]
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hcof : μ < Order.cof X) (hcc : AntichainBound P μ)
    (decides : I → P → X → Prop)
    (hconsistent : ∀ i p q x y, decides i p x → decides i q y →
      (∃ r, r ≤ p ∧ r ≤ q) → x = y) (p : P) :
    ¬ IsCofinal (⋃ i : I, {x : X | ∃ q ≤ p, decides i q x}) := by
  intro hc
  exact (not_le_of_gt hcof) ((Order.cof_le hc).trans
    (possible_range_bound μ hμ hI hcc decides hconsistent p))

end Erdos1168TauCetiProbe

#check TauCeti.Forcing.IsLtClosed.isLtDistributive
#check TauCeti.Forcing.IsKnaster
#check TauCeti.Forcing.PName.val
#check Cardinal.erdos_rado
#check TauCeti.infinite_pigeonhole_set_lift

#print axioms Erdos1168TauCetiProbe.full_product_countablyClosed
#print axioms Erdos1168TauCetiProbe.full_product_countablyDistributive

#print axioms Erdos1168TauCetiProbe.simultaneous_decisions
#print axioms Erdos1168TauCetiProbe.possible_values_bound

#print axioms Erdos1168TauCetiProbe.possible_range_bound
#print axioms Erdos1168TauCetiProbe.possible_range_not_cofinal

#print axioms Erdos1168TauCetiProbe.full_product_ltClosed
#print axioms Erdos1168TauCetiProbe.full_product_ltDistributive
