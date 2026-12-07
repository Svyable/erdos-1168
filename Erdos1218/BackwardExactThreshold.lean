module

public import Erdos1218.BackwardParallelTransversals

/-! Exact backward threshold: ordinal descent and one-neighbor future-block
obstructions, matched by parallel sparse-failure embeddings. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- Universal backward-bounded positive-transversal property for exactly
`θ` blocks indexed by the initial ordinal of `θ`. -/
def BackwardTransversalProperty (μ θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0


private def fiber (I A : Type) (i : I) : Set (I × A) := {x | x.1 = i}

private theorem fiber_card (I A : Type) (i : I) :
    #(fiber I A i) = #A := by
  let e : fiber I A i ≃ A :=
    { toFun := fun x => x.1.2
      invFun := fun a => ⟨(i, a), rfl⟩
      left_inv := by
        rintro ⟨⟨j, a⟩, hj⟩
        change j = i at hj
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact mk_congr e

private theorem fiber_disjoint (I A : Type) (i j : I) (hij : i ≠ j) :
    Disjoint (fiber I A i) (fiber I A j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij ((show x.1 = i from hi).symm.trans (show x.1 = j from hj))

/-- A single forbidden neighbor in a fixed earlier block already defeats
every transversal when the lower block bound is at most the block count. -/
theorem backward_future_block_obstruction (μ θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hθ : ℵ₀ ≤ θ) (hκ : κ ≤ θ) :
    ¬ BackwardTransversalProperty μ θ κ := by
  classical
  intro h
  let I := θ.ord.ToType
  have hinf : ℵ₀ ≤ #I := by rw [mk_ord_toType]; exact hθ
  letI : Infinite I := Cardinal.aleph0_le_mk_iff.mp hinf
  let i₀ : I := Classical.choice (show Nonempty I from inferInstance)
  let A := Set.Ioi i₀
  have hsmall0 : #(Set.Iic i₀) < #I :=
    mk_Iic_lt i₀ (by rw [mk_ord_toType, type_toType]) hinf
  have hA : #A = θ := by
    have hh := mk_compl_of_infinite (Set.Iic i₀) hsmall0
    rw [mk_ord_toType] at hh
    simpa only [A, Set.compl_Iic] using hh
  let W := fiber I A
  let c : Sym2 (I × A) → ℕ := Sym2.lift
    ⟨fun x y => if (x.1 = i₀ ∧ x.2.1 = y.1) ∨
        (y.1 = i₀ ∧ y.2.1 = x.1) then 0 else 1,
      fun x y => by simp only [or_comm]⟩
  have hc (x y : I × A) : c s(x, y) =
      (if (x.1 = i₀ ∧ x.2.1 = y.1) ∨
        (y.1 = i₀ ∧ y.2.1 = x.1) then 0 else 1) := rfl
  have hW (i : I) : κ ≤ #(W i) := by rw [fiber_card, hA]; exact hκ
  have hsmall (i j : I) (hij : i < j) (x : I × A) (hx : x ∈ W j) :
      #({y : I × A | y ∈ W i ∧ c s(y, x) = 0} : Set _) ≤ μ := by
    have hsub : ({y : I × A | y ∈ W i ∧ c s(y, x) = 0} : Set _).Subsingleton := by
      intro y hy z hz
      have one (w : I × A) (hw : w ∈ W i ∧ c s(w,x) = 0) :
          w.2.1 = x.1 := by
        have hfirst : w.1 = i := hw.1
        have hxfirst : x.1 = j := hx
        have hz' := hw.2
        rw [hc] at hz'
        split at hz'
        · rename_i ht
          rcases ht with hleft | hright
          · exact hleft.2
          · have hlt : i₀ < x.2.1 := x.2.2
            have hlt' : j < i := by simpa only [← hright.1, hxfirst, hright.2, hfirst] using hlt
            exact (lt_asymm hlt' hij).elim
        · contradiction
      exact Prod.ext ((show y.1 = i from hy.1).trans (show z.1 = i from hz.1).symm)
        (Subtype.ext ((one y hy).trans (one z hz).symm))
    exact (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub).trans hμ
  obtain ⟨g, _, hg, hp⟩ := h (I × A) W c hW (fiber_disjoint I A) hsmall
  let j : I := (g i₀).2.1
  have hj : i₀ < j := (g i₀).2.2
  have h₀ : (g i₀).1 = i₀ := hg i₀
  have h₁ : (g j).1 = j := hg j
  apply hp i₀ j hj
  rw [hc, if_pos (Or.inl ⟨h₀, h₁.symm⟩)]

/-- The ordinal-height obstruction works for any infinite initial-ordinal
index family, not only countably many blocks. -/
theorem backward_height_obstruction (μ θ κ : Cardinal.{0})
    (hμ : ℵ₀ ≤ μ) (hθ : ℵ₀ ≤ θ) (hκ : κ ≤ Order.succ μ) :
    ¬ BackwardTransversalProperty μ θ κ := by
  classical
  intro h
  let I := θ.ord.ToType
  let A := (Order.succ μ).ord.ToType
  let W := fiber I A
  let c : Sym2 (I × A) → ℕ := Sym2.lift
    ⟨fun x y => if (x.1 < y.1 ∧ y.2 < x.2) ∨
        (y.1 < x.1 ∧ x.2 < y.2) then 1 else 0,
      fun x y => by simp only [or_comm]⟩
  have hc (x y : I × A) : c s(x,y) =
      (if (x.1 < y.1 ∧ y.2 < x.2) ∨
        (y.1 < x.1 ∧ x.2 < y.2) then 1 else 0) := rfl
  have hz (i j : I) (hij : i < j) (a b : A) :
      c s((i,a),(j,b)) = 0 ↔ a ≤ b := by
    rw [hc]
    simp [hij, not_lt_of_ge hij.le, not_lt]
  have hW (i : I) : κ ≤ #(W i) := by
    rw [fiber_card, mk_ord_toType]
    exact hκ
  have hsmall (i j : I) (hij : i < j) (x : I × A) (hx : x ∈ W j) :
      #({y : I × A | y ∈ W i ∧ c s(y,x) = 0} : Set _) ≤ μ := by
    rcases x with ⟨k,b⟩
    change k = j at hx
    subst k
    let e : ({y : I × A | y ∈ W i ∧ c s(y,(j,b)) = 0} : Set _) ↪ Set.Iic b :=
      { toFun := by
          rintro ⟨⟨k,a⟩,hk,ha⟩
          change k = i at hk
          subst k
          exact ⟨a,(hz i j hij a b).mp ha⟩
        inj' := by
          rintro ⟨⟨k,a⟩,hk,ha⟩ ⟨⟨l,d⟩,hl,hd⟩ he
          apply Subtype.ext
          change k = i at hk
          change l = i at hl
          subst k
          subst l
          exact Prod.ext rfl (congrArg Subtype.val he) }
    have hA : #A = Order.succ μ := mk_ord_toType _
    have hlt := mk_Iic_lt b (by rw [hA, type_toType])
      (show ℵ₀ ≤ #A by rw [hA]; exact hμ.trans (Order.le_succ _))
    rw [hA] at hlt
    exact (Cardinal.mk_le_of_injective e.injective).trans (Order.lt_succ_iff.mp hlt)
  obtain ⟨g, _, hg, hp⟩ := h (I × A) W c hW (fiber_disjoint I A) hsmall
  have hω : ω ≤ θ.ord := omega0_le_ord.mpr hθ
  let q (n : ℕ) : I :=
    enum (α := I) (· < ·) ⟨(n : Ordinal), by
      rw [type_toType]
      exact (natCast_lt_omega0 n).trans_le hω⟩
  have hq (n : ℕ) : q n < q (n+1) := by
    apply (enum_lt_enum).mpr
    change (n : Ordinal) < ((n+1 : ℕ) : Ordinal)
    exact_mod_cast Nat.lt_succ_self n
  let a (n : ℕ) : A := (g (q n)).2
  have step (n : ℕ) : a (n+1) < a n := by
    have hh := hp (q n) (q (n+1)) (hq n)
    have he (i : I) : g i = (i,(g i).2) :=
      Prod.ext (show (g i).1 = i from hg i) rfl
    rw [he (q n), he (q (n+1))] at hh
    exact lt_of_not_ge (fun hle => hh ((hz _ _ (hq n) _ _).mpr hle))
  have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  have descend (b : A) : ∀ n, a n = b → False := by
    induction b using wf.induction with
    | h b ih =>
      intro n hn
      exact ih (a (n+1)) (hn ▸ step n) (n+1) rfl
  exact descend (a 0) 0 rfl

/-- Exact backward threshold for positive degree bound and infinite block count.
No GCH or regularity assumption is needed. -/
theorem backward_transversal_iff (μ θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hθ : ℵ₀ ≤ θ) :
    BackwardTransversalProperty μ θ κ ↔ Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ := by

  constructor
  · intro h
    constructor
    · by_contra hn
      have hle : κ ≤ Order.succ μ :=
        Order.lt_succ_iff.mp (lt_of_not_ge hn)
      by_cases hi : ℵ₀ ≤ μ
      · exact backward_height_obstruction μ θ κ hi hθ hle h
      · have hm : μ < ℵ₀ := lt_of_not_ge hi
        have hs : Order.succ μ < ℵ₀ := by
          rw [Cardinal.succ_eq_of_lt_aleph0 hm]
          exact Cardinal.add_lt_aleph0 hm Cardinal.one_lt_aleph0
        exact backward_future_block_obstruction μ θ κ hμ hθ
          (hle.trans (hs.le.trans hθ)) h
    · by_contra hn
      have hle : κ ≤ θ := Order.lt_succ_iff.mp (lt_of_not_ge hn)
      exact backward_future_block_obstruction μ θ κ hμ hθ hle h
  · rintro ⟨ha,hb⟩ V W c hW hdis hsmall
    have hh : Order.succ (max (Order.succ μ) θ) ≤ κ := by
      rcases le_total (Order.succ μ) θ with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    let ρ := max (Order.succ μ) θ
    have hρ : ℵ₀ ≤ ρ := hθ.trans (le_max_right _ _)
    have hμρ : μ < ρ := (Order.lt_succ_of_le (le_refl μ)).trans_le (le_max_left _ _)
    have hI : #(θ.ord.ToType) ≤ ρ := by rw [mk_ord_toType]; exact le_max_right _ _
    exact backward_transversal_parallel μ ρ hρ hμρ hI
      (fun i => (Erdos1218.EHR.mk_Iio_toType_lt i).trans_le (le_max_right _ _))
      W c (fun i => hh.trans (hW i)) hdis hsmall

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.backward_future_block_obstruction
#print axioms Erdos1168.TransversalSharpness.backward_height_obstruction
#print axioms Erdos1168.TransversalSharpness.backward_transversal_iff
