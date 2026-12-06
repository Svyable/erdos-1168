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

abbrev Code (J : Type u) :=
  ((J × J) → Set J) × Set J × (J → Set (J × J))

def trace {I J : Type u} (label : I → Set (Set J)) (test : J × J → Set J)
    (x : I) : Set (J × J) := {k | test k ∈ label x}

def decode {I J : Type u} (label : I → Set (Set J)) (c : Code J) : Set I :=
  {x | ∃ j ∈ c.2.1, trace label c.1 x = c.2.2 j}

/-- Every assignment on at most `#J` points agrees with one decoded set. -/
theorem exists_code {I J : Type u} (label : I ↪ Set (Set J))
    (D A : Set I) (hD : #D ≤ #J) :
    ∃ c : Code J, ∀ x ∈ D, x ∈ decode label c ↔ x ∈ A := by
  classical
  by_cases hd : Nonempty D
  · letI : Nonempty D := hd
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hD
    let g : J → D := Function.invFun e
    have hg (a : D) : g (e a) = a := Function.leftInverse_invFun e.injective a
    have sep (k : J × J) : ∃ t : Set J, g k.1 ≠ g k.2 →
        ¬ (t ∈ label (g k.1).1 ↔ t ∈ label (g k.2).1) := by
      by_cases he : g k.1 = g k.2
      · exact ⟨∅, fun hn => (hn he).elim⟩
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
  · exact ⟨(fun _ => ∅, ∅, fun _ => ∅), fun x hx => (hd ⟨⟨x, hx⟩⟩).elim⟩

theorem mk_code (J : Type u) (h : ℵ₀ ≤ #J) : #(Code J) = 2 ^ #J := by
  have hbig : ℵ₀ ≤ 2 ^ #J := h.trans (Cardinal.cantor _).le
  simp [Code, mk_prod, mk_arrow, mk_set, ← power_mul, mul_eq_self h, mul_eq_self hbig]

/-- A single family of at most `2 ^ #J` total assignments serves all
supports and all sign patterns on an alphabet of size at most `2 ^ (2 ^ #J)`. -/
theorem universal_extensions {I J : Type u} (hJ : ℵ₀ ≤ #J)
    (hI : #I ≤ 2 ^ (2 ^ #J)) :
    ∃ family : Set (Set I), #family ≤ 2 ^ #J ∧
      ∀ (D A : Set I), #D ≤ #J → ∃ B ∈ family, ∀ x ∈ D, x ∈ B ↔ x ∈ A := by
  classical
  obtain ⟨label⟩ := (Cardinal.le_def I (Set (Set J))).mp (by simpa only [mk_set] using hI)
  refine ⟨range (decode label), mk_range_le.trans (mk_code J hJ).le, ?_⟩
  intro D A hD
  obtain ⟨c, hc⟩ := exists_code label D A hD
  exact ⟨_, mem_range_self c, hc⟩

/-- At any infinite successor, a single total binary assignment extends
a full-sized subfamily whenever the double-power coding bounds hold. -/
theorem simultaneous_extension {I J V : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hV : #V = Order.succ μ) (hJ : ℵ₀ ≤ #J)
    (hI : #I ≤ 2 ^ (2 ^ #J)) (hsmall : 2 ^ #J ≤ μ)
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
  have hu : (⋃ b, fiber b) = univ := by ext v; simp [fiber]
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

#print axioms Erdos1168.Caliber.universal_extensions
#print axioms Erdos1168.Caliber.simultaneous_extension
