module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
# Block localization transfers to eventual domination

The cardinal calculation below is independent of PCF theory. A narrow
slalom cover of coded finite blocks of regular cardinals supplies a
dominating family of the same index size for their product. In the
application, PCF supplies a lower bound for the size of that family.
See research/GAPLESS-LOCALIZATION.md.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.SlalomTransfer

variable {A B : ℕ → Type u} [∀ i, LinearOrder (A i)]

/-- Eventual coordinatewise domination. -/
def Dominates (f g : ∀ i, A i) : Prop :=
  ∃ N : ℕ, ∀ i, N ≤ i → f i ≤ g i

/-- Eventual localization in a sequence of small sets. -/
def Localizes (g : ∀ n, B n) (S : ∀ n, Set (B n)) : Prop :=
  ∃ N : ℕ, ∀ n, N ≤ n → g n ∈ S n

/-- A set of cardinality strictly below the cofinality is bounded above. -/
theorem exists_upper_of_mk_lt_cof {V : Type u} [LinearOrder V]
    (T : Set V) (hT : #T < Order.cof V) :
    ∃ a : V, ∀ t ∈ T, t ≤ a := by
  by_contra! h
  have hc : IsCofinal T := by
    intro a
    obtain ⟨t, ht, hat⟩ := h a
    exact ⟨t, ht, hat.le⟩
  exact (not_le_of_gt hT) (Order.cof_le hc)

/-- Every localization cover transfers to a dominating family with the
same index type, provided blocks are coded faithfully and the widths
are below each decoded coordinate's cofinality. The map q sends the
target product coordinates to coding blocks and tends to infinity.
No scale or cardinal arithmetic is assumed here. -/
theorem domination_of_localization {J : Type u}
    (q : ℕ → ℕ) (decode : ∀ i, B (q i) → A i)
    (width : ℕ → Cardinal.{u})
    (S : J → ∀ n, Set (B n))
    (hsize : ∀ j n, #(S j n) ≤ width n)
    (hwidth : ∀ i, width (q i) < Order.cof (A i))
    (hq : ∀ N : ℕ, ∃ M : ℕ, ∀ i, M ≤ i → N ≤ q i)
    (hcode : ∀ f : ∀ i, A i, ∃ g : ∀ n, B n,
      ∀ i, decode i (g (q i)) = f i)
    (hcover : ∀ g : ∀ n, B n, ∃ j : J, Localizes g (S j)) :
    ∃ D : J → ∀ i, A i, ∀ f : ∀ i, A i, ∃ j : J, Dominates f (D j) := by
  classical
  have hbound (j : J) (i : ℕ) :
      ∃ a : A i, ∀ t ∈ decode i '' S j (q i), t ≤ a := by
    apply exists_upper_of_mk_lt_cof
    exact (mk_image_le.trans (hsize j (q i))).trans_lt (hwidth i)
  choose D hD using hbound
  refine ⟨D, ?_⟩
  intro f
  obtain ⟨g, hg⟩ := hcode f
  obtain ⟨j, N, hN⟩ := hcover g
  obtain ⟨M, hM⟩ := hq N
  refine ⟨j, M, ?_⟩
  intro i hi
  exact hD j i (f i) ⟨g (q i), hN (q i) (hM i hi), hg i⟩

/-- A lower bound on the cardinality of all dominating families is
inherited by all slalom covers under the same hypotheses. -/
theorem lower_bound_of_domination {J : Type u}
    (q : ℕ → ℕ) (decode : ∀ i, B (q i) → A i)
    (width : ℕ → Cardinal.{u})
    (S : J → ∀ n, Set (B n))
    (hsize : ∀ j n, #(S j n) ≤ width n)
    (hwidth : ∀ i, width (q i) < Order.cof (A i))
    (hq : ∀ N : ℕ, ∃ M : ℕ, ∀ i, M ≤ i → N ≤ q i)
    (hcode : ∀ f : ∀ i, A i, ∃ g : ∀ n, B n,
      ∀ i, decode i (g (q i)) = f i)
    (hcover : ∀ g : ∀ n, B n, ∃ j : J, Localizes g (S j))
    (c : Cardinal.{u})
    (hlower : ∀ T : Set (∀ i, A i),
      (∀ f : ∀ i, A i, ∃ g ∈ T, Dominates f g) → c ≤ #T) :
    c ≤ #J := by
  obtain ⟨D, hD⟩ := domination_of_localization q decode width S
    hsize hwidth hq hcode hcover
  have hT : ∀ f : ∀ i, A i, ∃ g ∈ range D, Dominates f g := by
    intro f
    obtain ⟨j, hj⟩ := hD f
    exact ⟨D j, ⟨j, rfl⟩, hj⟩
  exact (hlower (range D) hT).trans mk_range_le

end Erdos1168.SlalomTransfer

#print axioms Erdos1168.SlalomTransfer.domination_of_localization
#print axioms Erdos1168.SlalomTransfer.lower_bound_of_domination
