module

public import Erdos1218.EHR1168

/-!
# Simultaneous extension below a double power

A code describes one total binary assignment. Its tests and positive traces
are indexed by the support bound, independently of the size of the alphabet.
A partial assignment is specified by its support and its set of positive
points; values outside the support are irrelevant.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.Caliber

abbrev Code (J K : Type u) :=
  ((J × J) → K) × Set J × (J → Set (J × J))

def trace {I J K : Type u} (label : I → Set K) (test : J × J → K)
    (x : I) : Set (J × J) := {k | test k ∈ label x}

def decode {I J K : Type u} (label : I → Set K) (c : Code J K) : Set I :=
  {x | ∃ j ∈ c.2.1, trace label c.1 x = c.2.2 j}

/-- Every assignment on at most `#J` points agrees with one decoded set. -/
theorem exists_code {I J K : Type u} [Nonempty K] (label : I ↪ Set K)
    (D A : Set I) (hD : #D ≤ #J) :
    ∃ c : Code J K, ∀ x ∈ D, x ∈ decode label c ↔ x ∈ A := by
  classical
  by_cases hd : Nonempty D
  · let : Nonempty D := hd
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hD
    let g : J → D := Function.invFun e
    have hg (a : D) : g (e a) = a := Function.leftInverse_invFun e.injective a
    have sep (k : J × J) : ∃ t : K, g k.1 ≠ g k.2 →
        ¬ (t ∈ label (g k.1).1 ↔ t ∈ label (g k.2).1) := by
      by_cases he : g k.1 = g k.2
      · exact ⟨Classical.choice (inferInstance : Nonempty K), fun hn => (hn he).elim⟩
      · by_contra hn
        apply he
        apply Subtype.ext
        apply label.injective
        ext t
        by_contra ht
        exact hn ⟨t, fun _ => ht⟩
    choose test htest using sep
    have htrace : Function.Injective (fun a : D => trace label test a.1) := by
      intro a b hab
      by_contra hne
      have ht := htest (e a, e b)
      change g (e a) ≠ g (e b) → ¬
        (test (e a, e b) ∈ label (g (e a)).1 ↔ test (e a, e b) ∈ label (g (e b)).1) at ht
      rw [hg, hg] at ht
      exact ht hne (Set.ext_iff.mp hab (e a, e b))
    refine ⟨(test, {j | (g j).1 ∈ A}, fun j => trace label test (g j).1), ?_⟩
    intro x hx
    let a : D := ⟨x, hx⟩
    change (∃ j, (g j).1 ∈ A ∧ trace label test a.1 = trace label test (g j).1) ↔ a.1 ∈ A
    constructor
    · rintro ⟨j, hj, ht⟩
      have he : a = g j := htrace ht
      simpa only [he] using hj
    · intro ha
      exact ⟨e a, by simpa only [hg] using ha, by rw [hg]⟩
  · exact ⟨(fun _ => Classical.choice (inferInstance : Nonempty K), ∅, fun _ => ∅), fun x hx => (hd ⟨⟨x, hx⟩⟩).elim⟩

/-- Size of the index set for tests and positive traces. -/
theorem mk_code (J K : Type u) (h : ℵ₀ ≤ #J) :
    #(Code J K) = (#K ^ #J) * (2 ^ #J) := by
  have hbig : ℵ₀ ≤ 2 ^ #J := h.trans (Cardinal.cantor _).le
  simp [Code, mk_prod, mk_set, ← power_mul, mul_eq_self h, mul_eq_self hbig]

/-- Each partial binary assignment is represented by a support and a
positive set. A family is universal if one of its members agrees on
the entire support of each such assignment. -/
def Universal {I : Type u} (ν : Cardinal.{u}) (F : Set (Set I)) : Prop :=
  ∀ (D A : Set I), #D ≤ ν → ∃ B ∈ F, ∀ x ∈ D, x ∈ B ↔ x ∈ A

theorem extensions_of_labels {I J K : Type u} [Nonempty K] (hJ : ℵ₀ ≤ #J)
    (label : I ↪ Set K) :
    ∃ F : Set (Set I), #F ≤ (#K ^ #J) * (2 ^ #J) ∧ Universal (#J) F := by
  refine ⟨range (decode (J := J) label), mk_range_le.trans (mk_code J K hJ).le, ?_⟩
  intro D A hD
  obtain ⟨c, hc⟩ := exists_code label D A hD
  exact ⟨_, mem_range_self c, hc⟩

/-- Already the two-point assignments force an injection of the alphabet
into the power set of any universal family. -/
theorem alphabet_bound {I : Type u} {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    {F : Set (Set I)} (hF : Universal ν F) : #I ≤ 2 ^ #F := by
  let signature (x : I) : Set F := {B | x ∈ B.1}
  have hinj : Function.Injective signature := by
    classical
    intro a b he
    by_contra hne
    let D : Set I := {a, b}
    have hf : D.Finite := by dsimp [D]; simp
    let : Fintype D := hf.fintype
    have hD : #D ≤ ν := (Cardinal.lt_aleph0_of_finite D).le.trans hν
    obtain ⟨B, hb, hh⟩ := hF D {a} hD
    have haB : a ∈ B := (hh a (by simp [D])).2 (by simp)
    have hbB : b ∈ B := (Set.ext_iff.mp he (⟨B, hb⟩ : F)).mp haB
    exact hne ((Set.mem_singleton_iff.mp ((hh b (by simp [D])).1 hbB)).symm)
  simpa only [mk_set] using (mk_le_of_injective hinj)

theorem two_pow_mono {a b : Cardinal.{u}} (hab : a ≤ b) :
    (2 : Cardinal.{u}) ^ a ≤ 2 ^ b := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def a.ord.ToType b.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hab)
  have hm (S : Set a.ord.ToType) (x : a.ord.ToType) : e x ∈ e '' S ↔ x ∈ S :=
    ⟨fun ⟨y, hy, he⟩ => e.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hinj : Function.Injective (fun S : Set a.ord.ToType => e '' S) := by
    intro S T he
    ext x
    exact (hm S x).symm.trans ((Set.ext_iff.mp he (e x)).trans (hm T x))
  simpa only [mk_set, mk_ord_toType] using mk_le_of_injective hinj

/-- Exact criterion at any infinite budget closed under support-sized
powers. The forward direction needs only two-point tests. -/
theorem universal_iff {I J K : Type u} [Nonempty K] (hJ : ℵ₀ ≤ #J)
    (hbits : 2 ^ #J ≤ #K) (hclosed : #K ^ #J = #K) :
    (∃ F : Set (Set I), #F ≤ #K ∧ Universal (#J) F) ↔ #I ≤ 2 ^ #K := by
  constructor
  · rintro ⟨F, hF, hall⟩
    refine (alphabet_bound hJ hall).trans ?_
    exact two_pow_mono hF
  · intro hI
    obtain ⟨label⟩ := (Cardinal.le_def I (Set K)).mp (by simpa only [mk_set] using hI)
    obtain ⟨F, hF, hall⟩ := extensions_of_labels hJ label
    have hk : ℵ₀ ≤ #K := hJ.trans ((Cardinal.cantor _).le.trans hbits)
    rw [hclosed] at hF
    exact ⟨F, hF.trans ((mul_le_mul' le_rfl hbits).trans (mul_eq_self hk).le), hall⟩

/-- The double-power bound supplies a closed budget at every infinite support size. -/
theorem universal_extensions {I J : Type u} (hJ : ℵ₀ ≤ #J)
    (hI : #I ≤ 2 ^ ((2 : Cardinal.{u}) ^ #J)) :
    ∃ F : Set (Set I), #F ≤ 2 ^ #J ∧ Universal (#J) F := by
  have hb : 2 ^ #J ≤ #(Set J) := by rw [mk_set]
  have hc : #(Set J) ^ #J = #(Set J) := by rw [mk_set, ← power_mul, mul_eq_self hJ]
  simpa only [mk_set] using
    ((universal_iff (I := I) (K := Set J) hJ hb hc).2 (by simpa only [mk_set] using hI))

/-- At any infinite successor, a single total binary assignment extends
a full-sized subfamily whenever the double-power coding bounds hold. -/
theorem simultaneous_extension {I J V : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hV : #V = Order.succ μ) (hJ : ℵ₀ ≤ #J)
    (hI : #I ≤ 2 ^ ((2 : Cardinal.{u}) ^ #J)) (hsmall : 2 ^ #J ≤ μ)
    (D A : V → Set I) (hsupp : ∀ v, #(D v) ≤ #J) :
    ∃ (B : Set I) (S : Set V), #S = #V ∧
      ∀ v ∈ S, ∀ x ∈ D v, x ∈ B ↔ x ∈ A v := by
  classical
  obtain ⟨F, hF, hall⟩ := universal_extensions hJ hI
  have hex (v : V) : ∃ B : F, ∀ x ∈ D v, x ∈ B.1 ↔ x ∈ A v := by
    obtain ⟨B, hB, hh⟩ := hall (D v) (A v) (hsupp v)
    exact ⟨⟨B, hB⟩, hh⟩
  choose f hf using hex
  let fiber (b : F) : Set V := {v | f v = b}
  have hu : (⋃ b, fiber b) = Set.univ := by ext v; simp [fiber]
  have hlarge : ∃ b, μ < #(fiber b) := by
    by_contra! h
    have hle := Erdos1218.EHR.mk_iUnion_le_mul fiber h
    rw [hu, mk_univ, hV] at hle
    have hbad : Order.succ μ ≤ μ := hle.trans
      ((mul_le_mul' (hF.trans hsmall) le_rfl).trans (mul_eq_self hμ).le)
    exact (not_le_of_gt (Order.lt_succ_of_not_isMax (not_isMax μ))) hbad
  obtain ⟨b, hb⟩ := hlarge
  refine ⟨b.1, fiber b, le_antisymm (mk_le_of_injective (Subtype.val_injective)) ?_, ?_⟩
  · rw [hV]
    exact Order.succ_le_of_lt hb
  · intro v hv
    change f v = b at hv
    simpa only [← hv] using hf v

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.universal_iff
#print axioms Erdos1168.Caliber.universal_extensions
#print axioms Erdos1168.Caliber.simultaneous_extension
