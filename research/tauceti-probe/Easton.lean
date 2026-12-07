module

public import Cohen
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Easton decision-range lemma

An abstract product decision interface. We use a fresh-value recursion,
not a maximal predense front: failure of a small range below every tail
strengthening would produce an antichain of successor cardinality in
the prefix. No forcing extension semantics are assumed or claimed.
-/

@[expose] public section

open Cardinal Ordinal Set TauCeti.Forcing
open Erdos1168TauCetiProbe

universe u

namespace Erdos1168Easton

variable {P Q X : Type u} [Preorder P] [Preorder Q]

/-- Possible decisions below a fixed prefix and tail. -/
def values (d : P → Q → X → Prop) (p₀ : P) (q₀ : Q) : Set X :=
  {x | ∃ p ≤ p₀, ∃ q ≤ q₀, d p q x}

theorem values_mono (d : P → Q → X → Prop) (p₀ : P)
    {q q' : Q} (h : q' ≤ q) :
    values d p₀ q' ⊆ values d p₀ q := by
  rintro x ⟨p, hp, s, hs, hx⟩
  exact ⟨p, hp, s, hs.trans h, hx⟩

/-- A decision relation is consistent at coordinatewise compatible
conditions. This is weaker than assuming a full forcing semantics. -/
def Consistent (d : P → Q → X → Prop) : Prop :=
  ∀ p q p' q' x y, d p q x → d p' q' y →
    (∃ r : P, r ≤ p ∧ r ≤ p') →
    (∃ s : Q, s ≤ q ∧ s ≤ q') → x = y

/-- One decision coordinate. An antichain bound μ in the prefix and
<μ⁺-closure in the tail suffice to shrink its possible-value set to μ
by strengthening only the tail. No density or monotonicity of d is
required for this upper bound. -/
theorem single_value_bound (μ : Cardinal.{u})
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (d : P → Q → X → Prop) (hd : Consistent d) (p₀ : P) (q₀ : Q) :
    ∃ q ≤ q₀, #(values d p₀ q) ≤ μ := by
  classical
  by_contra hbad
  have hlarge (q : Q) (hq : q ≤ q₀) : μ < #(values d p₀ q) :=
    lt_of_not_ge (fun hs => hbad ⟨q, hq, hs⟩)
  have hne : (values d p₀ q₀).Nonempty :=
    mk_set_ne_zero_iff.mp (ne_of_gt ((show (0 : Cardinal.{u}) ≤ μ from zero_le).trans_lt (hlarge q₀ le_rfl)))
  obtain ⟨x₀, _⟩ := hne
  let J := (Order.succ μ).ord.ToType
  have hJ : #J = Order.succ μ := mk_ord_toType _
  have hsmall (i : J) : #(Iio i) < Order.succ μ := by
    have he : ord #J = typeLT J := by
      rw [hJ]
      exact (Ordinal.type_toType _).symm
    have h := mk_Iio_lt i he
    rwa [hJ] at h
  let T := P × Q × X
  let Good (i : J) (s : ∀ j : J, j < i → T) (t : T) : Prop :=
    t.1 ≤ p₀ ∧ t.2.1 ≤ q₀ ∧ d t.1 t.2.1 t.2.2 ∧
      ∀ j (hj : j < i), t.2.1 ≤ (s j hj).2.1 ∧ t.2.2 ≠ (s j hj).2.2
  let F (i : J) (s : ∀ j : J, j < i → T) : T :=
    if h : ∃ t, Good i s t then h.choose else (p₀,q₀,x₀)
  let seq : J → T := WellFoundedLT.fix F
  have hseq (i : J) : seq i = F i (fun j _ => seq j) :=
    WellFoundedLT.fix_eq F i
  have key (i : J) : Good i (fun j _ => seq j) (seq i) := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hbase : ∃ q ≤ q₀, ∀ j < i, q ≤ (seq j).2.1 := by
        rcases isEmpty_or_nonempty (Iio i) with hE | ⟨⟨j₀,hj₀⟩⟩
        · exact ⟨q₀, le_rfl, fun j hj => (hE.false ⟨j,hj⟩).elim⟩
        · have : Nonempty (Iio i) := ⟨⟨j₀,hj₀⟩⟩
          obtain ⟨q,hq⟩ := hQ.exists_le (hsmall i)
            (f := fun j : Iio i => (seq j.1).2.1)
            (antitone_iff_forall_lt.2 fun j k hjk =>
              ((ih k.1 k.2).2.2.2 j.1 hjk).1)
          exact ⟨q, (hq ⟨j₀,hj₀⟩).trans (ih j₀ hj₀).2.1,
            fun j hj => hq ⟨j,hj⟩⟩
      obtain ⟨q,hq,hprev⟩ := hbase
      let V : Set X := range (fun j : Iio i => (seq j.1).2.2)
      have hV : #V ≤ μ :=
        mk_range_le.trans (Order.lt_succ_iff.mp (hsmall i))
      have hns : ¬ values d p₀ q ⊆ V :=
        fun hs => (not_le_of_gt (hlarge q hq))
          ((mk_le_mk_of_subset hs).trans hV)
      obtain ⟨x,hx,hxV⟩ := Set.not_subset.mp hns
      obtain ⟨p,hp,s,hs,hdec⟩ := hx
      have hg : ∃ t, Good i (fun j _ => seq j) t := by
        refine ⟨(p,s,x), hp, hs.trans hq, hdec, ?_⟩
        intro j hj
        refine ⟨hs.trans (hprev j hj), ?_⟩
        intro he
        exact hxV ⟨⟨j,hj⟩,he.symm⟩
      have he : seq i = hg.choose := (hseq i).trans (by simp [F,hg])
      rw [he]
      exact hg.choose_spec
  have hinc (i j : J) (hij : i < j) :
      ¬ ∃ p : P, p ≤ (seq i).1 ∧ p ≤ (seq j).1 := by
    intro hc
    have hi := key i
    have hj := key j
    exact (hj.2.2.2 i hij).2
      ((hd _ _ _ _ _ _ hi.2.2.1 hj.2.2.1 hc
        ⟨(seq j).2.1,(hj.2.2.2 i hij).1,le_rfl⟩).symm)
  let f : J → P := fun i => (seq i).1
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact hinc i j hij ⟨f i,le_rfl,le_of_eq he⟩
    · exact hinc j i hji ⟨f j,le_rfl,le_of_eq he.symm⟩
  have hA : ∀ p ∈ range f, ∀ q ∈ range f, p ≠ q →
      ¬ ∃ r : P, r ≤ p ∧ r ≤ q := by
    rintro p ⟨i,rfl⟩ q ⟨j,rfl⟩ hneq hc
    have hij : i ≠ j := fun h => hneq (congrArg f h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hinc i j h hc
    · obtain ⟨r,hrp,hrq⟩ := hc
      exact hinc j i h ⟨r,hrq,hrp⟩
  have hbound := hP (range f) hA
  have he : #(range f) = #J := mk_congr (Equiv.ofInjective f hinj).symm
  rw [he,hJ] at hbound
  exact (not_le_of_gt (Order.lt_succ μ)) hbound

/-- Simultaneously shrink at most μ decision-coordinate ranges. The
small-range sets are dense and downward closed; Tau Ceti supplies
distributivity from closure, avoiding a second transfinite recursion. -/
theorem simultaneous_value_bound {I : Type u} (μ : Cardinal.{u})
    (hI : #I ≤ μ) (hP : AntichainBound P μ)
    (hQ : IsLtClosed (Order.succ μ) Q)
    (d : I → P → Q → X → Prop) (hd : ∀ i, Consistent (d i))
    (p₀ : P) (q₀ : Q) :
    ∃ q ≤ q₀, ∀ i, #(values (d i) p₀ q) ≤ μ := by
  let D (i : I) : Set Q := {q | #(values (d i) p₀ q) ≤ μ}
  have hD (i : I) : IsCoinitial (D i) := by
    intro q
    obtain ⟨s,hs,hcard⟩ := single_value_bound μ hP hQ (d i) (hd i) p₀ q
    exact ⟨s,hcard,hs⟩
  have hlow (i : I) : IsLowerSet (D i) := by
    intro a b hba ha
    exact (mk_le_mk_of_subset (values_mono (d i) p₀ hba)).trans ha
  obtain ⟨q,hq,hqq⟩ := hQ.isLtDistributive.isCoinitial_iInter
    (Order.lt_succ_iff.mpr hI) hD hlow q₀
  exact ⟨q,hqq,fun i => mem_iInter.mp hq i⟩

/-- Direct product decision-range version of the Easton lemma. For
infinite μ the union of at most μ possible-value sets, each of size
at most μ, still has size at most μ. -/
theorem product_range_bound {I : Type u} (μ : Cardinal.{u})
    (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ) (hP : AntichainBound P μ)
    (hQ : IsLtClosed (Order.succ μ) Q)
    (d : I → P → Q → X → Prop) (hd : ∀ i, Consistent (d i))
    (p₀ : P) (q₀ : Q) :
    ∃ q ≤ q₀, #(⋃ i : I, values (d i) p₀ q) ≤ μ := by
  obtain ⟨q,hq,hval⟩ := simultaneous_value_bound μ hI hP hQ d hd p₀ q₀
  refine ⟨q,hq,?_⟩
  have hu : #(⋃ i : I, values (d i) p₀ q) ≤ #I * μ :=
    mk_iUnion_le_sum_mk.trans (by
      simpa only [sum_const'] using
        (sum_le_sum (fun i : I => #(values (d i) p₀ q)) (fun _ => μ) hval))
  exact hu.trans ((mul_le_mul' hI le_rfl).trans (mul_eq_self hμ).le)

/-- In an order of larger cofinality, a pure-tail strengthening
therefore bounds the entire possible decision range away from cofinality. -/
theorem product_range_not_cofinal {I : Type u} [LinearOrder X]
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hcof : μ < Order.cof X) (hP : AntichainBound P μ)
    (hQ : IsLtClosed (Order.succ μ) Q)
    (d : I → P → Q → X → Prop) (hd : ∀ i, Consistent (d i))
    (p₀ : P) (q₀ : Q) :
    ∃ q ≤ q₀, ¬ IsCofinal (⋃ i : I, values (d i) p₀ q) := by
  obtain ⟨q,hq,hrange⟩ := product_range_bound μ hμ hI hP hQ d hd p₀ q₀
  exact ⟨q,hq,fun hc => (not_le_of_gt hcof) ((Order.cof_le hc).trans hrange)⟩

/-- Concrete application: a full-support Cohen prefix whose cutoff and
index sizes are at most ν⁺ and ν respectively, and a regular closed tail.
The single arithmetic input 2^ν = μ converts the prefix bound to μ.
No generic-extension semantics are assumed. -/
theorem cohen_split_range_not_cofinal
    {I J K X : Type u} [LinearOrder X]
    (A : I → Type u) (α : I → Cardinal.{u})
    (B : J → Type u) (β : J → Cardinal.{u})
    (ν μ : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (hμ : ℵ₀ ≤ μ)
    (hpow : 2 ^ ν = μ)
    (hI : #I ≤ ν) (hα : ∀ i, α i ≤ Order.succ ν)
    (hαinf : ∀ i, ℵ₀ ≤ α i)
    (hβreg : ∀ j, (β j).IsRegular)
    (hβ : ∀ j, Order.succ μ ≤ β j)
    (hK : #K ≤ μ) (hcof : μ < Order.cof X)
    (d : K → (∀ i, Erdos1168Cohen.Condition (A i) (α i)) →
      (∀ j, Erdos1168Cohen.Condition (B j) (β j)) → X → Prop)
    (hd : ∀ k, Consistent (d k))
    (p₀ : ∀ i, Erdos1168Cohen.Condition (A i) (α i))
    (q₀ : ∀ j, Erdos1168Cohen.Condition (B j) (β j)) :
    ∃ q ≤ q₀, ¬ IsCofinal (⋃ k : K, values (d k) p₀ q) := by
  have hP : AntichainBound (∀ i, Erdos1168Cohen.Condition (A i) (α i)) μ := by
    rw [← hpow]
    exact Erdos1168Cohen.full_product_antichain_bound A α ν hν hI hα hαinf
  have hQ : IsLtClosed (Order.succ μ)
      (∀ j, Erdos1168Cohen.Condition (B j) (β j)) :=
    full_product_ltClosed _ _ (fun j => (Erdos1168Cohen.ltClosed (hβreg j)).mono (hβ j))
  exact product_range_not_cofinal μ hμ hK hcof hP hQ d hd p₀ q₀

end Erdos1168Easton

#print axioms Erdos1168Easton.values_mono
#print axioms Erdos1168Easton.single_value_bound
#print axioms Erdos1168Easton.simultaneous_value_bound
#print axioms Erdos1168Easton.product_range_bound
#print axioms Erdos1168Easton.product_range_not_cofinal

#print axioms Erdos1168Easton.cohen_split_range_not_cofinal
