module

public import Erdos1218.RainbowClique
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Countable anchor closure and positive partition relations

If every zero-homogeneous set has size at most μ, a set of size μ^ℵ₀
closed under maximal zero sets of countable-anchor regions exhausts
the vertex set. Otherwise an outsider specifies a countable anchor
for each positive color it sees; the resulting maximal zero set
cannot dominate the outsider without creating a positive triangle.

This is the direct combinatorial version of the closed elementary
submodel proof. No model theory, GCH, strong limit or forcing needed.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.AnchorClosure

open Erdos1168.RainbowClique

variable {V : Type} (c : Sym2 V → ℕ)

/-- A region specified by at most one anchor for each positive color. -/
def region (a : ℕ → Option V) : Set V :=
  {y | ∀ n x, a n = some x → x ≠ y ∧ c s(x,y) = n+1}

/-- A set closed under a selected maximal zero set for every countable
anchor pattern drawn from it cannot have an outsider. -/
theorem no_outsider_of_closed (D : Set V) (M : Set V → Set V)
    (hsub : ∀ R, M R ⊆ R)
    (hdom : ∀ R y, y ∈ R → y ∉ M R →
      ∃ x ∈ M R, ∃ n, y ∈ star c R x n)
    (hclosed : ∀ a : ℕ → Option V,
      (∀ n x, a n = some x → x ∈ D) → M (region c a) ⊆ D)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) :
    D = univ := by
  classical
  apply Set.eq_univ_of_forall
  intro y
  by_contra hy
  let a (n : ℕ) : Option V :=
    if h : ∃ x ∈ D, c s(x,y) = n+1 then some h.choose else none
  have ha (n : ℕ) (x : V) (he : a n = some x) :
      x ∈ D ∧ c s(x,y) = n+1 := by
    unfold a at he
    split at he
    · rename_i h
      have hx := Option.some.inj he
      exact hx ▸ h.choose_spec
    · simp at he
  have hyR : y ∈ region c a := by
    intro n x he
    exact ⟨fun h => hy (h ▸ (ha n x he).1), (ha n x he).2⟩
  have hm := hclosed a (fun n x he => (ha n x he).1)
  obtain ⟨z,hz,n,he⟩ := hdom _ y hyR (fun h => hy (hm h))
  have hpos : c s(z,y) = n+1 := he.2.2
  have hex : ∃ x ∈ D, c s(x,y) = n+1 := ⟨z,hm hz,hpos⟩
  have han : a n = some hex.choose := by simp [a, hex]
  have hxR := hsub _ hz n hex.choose han
  exact htri n hex.choose z y hxR.1
    (fun h => hy (h ▸ hex.choose_spec.1)) he.2.1
    hxR.2 hex.choose_spec.2 hpos

/-- Close a set under all countable patterns by an ω₁-length iteration.
The size bound uses only μ≥ℵ₀, η≥μ, η^ℵ₀=η, and η≥ℵ₁. -/
theorem exists_closed (M : Set V → Set V) (μ η : Cardinal.{0})
    (hμ : μ ≤ η) (hη : ℵ₁ ≤ η) (hpow : η ^ ℵ₀ = η)
    (hM : ∀ R, #(M R) ≤ μ) :
    ∃ D : Set V, #D ≤ η ∧ ∀ a : ℕ → Option V,
      (∀ n x, a n = some x → x ∈ D) → M (region c a) ⊆ D := by
  classical
  let J := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hJ : #J ≤ η := (mk_ord_toType _).le.trans hη
  have hinf : ℵ₀ ≤ η := aleph0_lt_aleph_one.le.trans hη
  have hcof : ℵ₀ < Order.cof J := by
    change ℵ₀ < Order.cof (ℵ₁ : Cardinal.{0}).ord.ToType
    rw [Ordinal.cof_toType]
    have hr : IsRegular (ℵ₁ : Cardinal.{0}) := by
      rw [show (ℵ₁ : Cardinal.{0}) = Order.succ ℵ₀ from by simp [← succ_aleph]]
      exact isRegular_succ le_rfl
    rw [hr.cof_ord]
    exact aleph0_lt_aleph_one
  let step (S : Set V) : Set V :=
    ⋃ a : ℕ → Option S, M (region c (fun n => (a n).map Subtype.val))
  have step_small (S : Set V) (hS : #S ≤ η) : #(step S) ≤ η := by
    have hopt : #(Option S) ≤ η := by
      rw [mk_option]
      exact (add_le_add hS (one_le_aleph0.trans hinf)).trans (add_eq_self hinf).le
    have hA : #(ℕ → Option S) ≤ η := by
      simp only [mk_arrow, lift_id, mk_nat]
      exact (power_le_power_right hopt).trans hpow.le
    exact (Erdos1218.EHR.mk_iUnion_le_mul _ (fun a => (hM _).trans hμ)).trans
      ((mul_le_mul' hA le_rfl).trans (mul_eq_self hinf).le)
  let rest (j : J) (p : ∀ i : J, i < j → Set V) : Set V :=
    ⋃ i : Iio j, p i.1 i.2
  let P : J → Set V := wellFounded_lt.fix (fun j p => step (rest j p))
  have hP (j : J) : P j = step (rest j (fun i _ => P i)) :=
    WellFounded.fix_eq wellFounded_lt _ j
  have hsmall (j : J) : #(P j) ≤ η := by
    let wf : WellFounded (fun a b : J => a < b) := wellFounded_lt
    refine wf.induction j ?_
    intro j ih
    rw [hP]
    apply step_small
    have hI : #(Iio j) ≤ η := (mk_set_le _).trans hJ
    exact (Erdos1218.EHR.mk_iUnion_le_mul _ (fun i : Iio j => ih i.1 i.2)).trans
      ((mul_le_mul' hI le_rfl).trans (mul_eq_self hinf).le)
  let D : Set V := ⋃ j, P j
  have hD : #D ≤ η :=
    (Erdos1218.EHR.mk_iUnion_le_mul P hsmall).trans
      ((mul_le_mul' hJ le_rfl).trans (mul_eq_self hinf).le)
  refine ⟨D,hD,?_⟩
  intro a ha
  have stage (n : ℕ) : ∃ i : J, ∀ x, a n = some x → x ∈ P i := by
    cases he : a n with
    | none =>
      have hn : Nonempty J := by
        apply mk_ne_zero_iff.mp
        rw [show #J = ℵ₁ from mk_ord_toType _]
        exact (aleph0_pos.trans aleph0_lt_aleph_one).ne'
      obtain ⟨i⟩ := hn
      exact ⟨i, by simp [he]⟩
    | some x =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ha n x he)
      exact ⟨i, fun y hy => (Option.some.inj (he.symm.trans hy)) ▸ hi⟩
  choose i hi using stage
  have hb : ∃ j : J, ∀ n, i n < j := by
    by_contra! hn
    have hc : IsCofinal (range i) := fun j => by
      obtain ⟨n,hn⟩ := hn j
      exact ⟨i n, mem_range_self n, hn⟩
    exact hcof.not_ge ((Order.cof_le hc).trans (mk_range_le.trans_eq mk_nat))
  obtain ⟨j,hj⟩ := hb
  let S := rest j (fun k _ => P k)
  have hmem (n : ℕ) (x : V) (he : a n = some x) : x ∈ S :=
    mem_iUnion.mpr ⟨⟨i n,hj n⟩,hi n x he⟩
  let a' (n : ℕ) : Option S :=
    match he : a n with
    | none => none
    | some x => some ⟨x,hmem n x he⟩
  have he : (fun n => (a' n).map Subtype.val) = a := by
    funext n
    unfold a'
    split <;> simp_all
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  rw [hP]
  change x ∈ step S
  apply mem_iUnion.mpr
  exact ⟨a',he.symm ▸ hx⟩

/-- The positive partition bound. If μ is infinite, a graph covered by
countably many triangle-free edge classes on more than μ^ℵ₀ vertices
has a zero-homogeneous subset of size strictly larger than μ. -/
theorem large_zero_above_power (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hV : μ ^ ℵ₀ < #V)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) :
    ∃ B : Set V, μ < #B ∧ ZeroOn c B := by
  classical
  by_contra! hit
  have localCover (R : Set V) :
      ∃ M ⊆ R, #M ≤ μ ∧ ∀ y ∈ R, y ∉ M →
        ∃ x ∈ M, ∃ n, y ∈ star c R x n := by
    obtain ⟨M,hs,hz,hd⟩ := exists_zero_cover c R
    exact ⟨M,hs,le_of_not_gt (fun h => hit M h hz),hd⟩
  choose M hs hm hd using localCover
  let η : Cardinal.{0} := μ ^ ℵ₀
  have hμη : μ ≤ η := by
    simpa only [η, power_one] using
      (power_le_power_left (aleph0_pos.trans_le hμ).ne' one_le_aleph0 :
        μ ^ 1 ≤ μ ^ ℵ₀)
  have hη : ℵ₁ ≤ η := by
    have h2 : (2 : Cardinal.{0}) ≤ μ :=
      (natCast_le_aleph0 (n := 2)).trans hμ
    have hc : ℵ₀ < (2 : Cardinal.{0}) ^ ℵ₀ := cantor _
    exact aleph_one_le_iff.mpr (hc.trans_le (power_le_power_right h2))
  have hpow : η ^ ℵ₀ = η := by
    dsimp only [η]
    rw [← power_mul, mul_eq_self le_rfl]
  obtain ⟨D,hD,hclosed⟩ := exists_closed c M μ η hμη hη hpow hm
  have he := no_outsider_of_closed c D M hs hd hclosed htri
  rw [he,mk_univ] at hD
  exact hV.not_ge hD

/-- The closed-power successor case of the positive relation. -/
theorem ramsey_succ_of_countable_power (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hpow : μ ^ ℵ₀ = μ) : CardinalCountableColorRamsey (Order.succ μ) := by
  classical
  intro c
  by_cases htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False
  · have hV : μ ^ ℵ₀ < #((Order.succ μ).ord.ToType) := by
      rw [hpow,mk_ord_toType]
      exact Order.lt_succ _
    obtain ⟨B,hB,hz⟩ := large_zero_above_power c μ hμ hV htri
    exact Or.inl ⟨B,hz,le_antisymm ((mk_set_le B).trans (mk_ord_toType _).le)
      (Order.succ_le_of_lt hB)⟩
  · push_neg at htri
    exact Or.inr htri

end Erdos1168.AnchorClosure

#print axioms Erdos1168.AnchorClosure.no_outsider_of_closed
#print axioms Erdos1168.AnchorClosure.exists_closed
#print axioms Erdos1168.AnchorClosure.large_zero_above_power
#print axioms Erdos1168.AnchorClosure.ramsey_succ_of_countable_power
