module

public import Erdos1218.OrderedTransversalThreshold

/-! Forward-bounded independent transversals: predecessor-local greedy
reduction and exact two-cardinal classification. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- For an initial-ordinal family of exactly `θ` disjoint blocks, each
of size at least `κ`, require zero-neighborhoods into later blocks
to have size at most `μ`. If `twoSided` is true also require the
backward bounds. -/
def ForwardTransversalProperty (μ θ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, (if twoSided then i ≠ j else j < i) → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- The binary restriction of the forward transversal property, with
the same forbidden color zero. -/
def BinaryForwardTransversalProperty (μ θ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ p, c p ≤ 1) →
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, (if twoSided then i ≠ j else j < i) → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- Greedy recursion requires only a local predecessor-product bound.
No bound on the total number of blocks is needed here. -/
theorem positive_transversal_forward_local
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (μ : Cardinal.{0}) (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, #(Set.Iio i) * μ < #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  classical
  let bad (i : I) (prev : ∀ j, j < i → W j) : Set V :=
    ⋃ j : Set.Iio i, {x : V | x ∈ W i ∧ c s(x, (prev j.1 j.2).1) = 0}
  have hbad (i : I) (prev : ∀ j, j < i → W j) :
      #(bad i prev) ≤ #(Set.Iio i) * μ :=
    Erdos1218.EHR.mk_iUnion_le_mul _ (fun j =>
      hsmall i j.1 j.2 (prev j.1 j.2).1 (prev j.1 j.2).2)
  have fresh (i : I) (prev : ∀ j, j < i → W j) :
      ∃ x ∈ W i, x ∉ bad i prev := by
    by_contra! h
    exact (not_le_of_gt (hW i)) ((mk_le_mk_of_subset h).trans (hbad i prev))
  let F (i : I) (prev : ∀ j, j < i → W j) : W i :=
    ⟨(fresh i prev).choose, (fresh i prev).choose_spec.1⟩
  let p : ∀ i, W i := wellFounded_lt.fix F
  have hp (i : I) : p i = F i (fun j _ => p j) :=
    WellFounded.fix_eq wellFounded_lt F i
  let f : I → V := fun i => (p i).1
  have hf (i : I) : f i ∈ W i := (p i).2
  refine ⟨f, ?_, hf, ?_⟩
  · intro i j he
    by_contra hn
    exact (Set.disjoint_left.mp (hdis i j hn)) (hf i) (he ▸ hf j)
  · intro i j hij hz
    have havoid : (p j).1 ∉ bad j (fun k _ => p k) := by
      rw [hp j]
      exact (fresh j (fun k _ => p k)).choose_spec.2
    apply havoid
    refine mem_iUnion.2 ⟨⟨i, hij⟩, (p j).2, ?_⟩
    change c s((p j).1, (p i).1) = 0
    rw [Sym2.eq_swap]
    exact hz

private def labelBlock (I : Type) (τ : Cardinal.{0}) (i : I) :
    Set (I × τ.ord.ToType) := {x | x.1 = i}

private theorem labelBlock_card (I : Type) (τ : Cardinal.{0}) (i : I) :
    #(labelBlock I τ i) = τ := by
  let e : labelBlock I τ i ≃ τ.ord.ToType :=
    { toFun := fun x => x.1.2
      invFun := fun a => ⟨(i, a), rfl⟩
      left_inv := by
        rintro ⟨⟨j, a⟩, hj⟩
        change j = i at hj
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact (mk_congr e).trans (mk_ord_toType _)

private theorem labelBlock_disjoint (I : Type) (τ : Cardinal.{0})
    (i j : I) (hij : i ≠ j) : Disjoint (labelBlock I τ i) (labelBlock I τ j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij ((show x.1 = i from hi).symm.trans (show x.1 = j from hj))

/-- The exact threshold with forward bounds, with or without additional
backward bounds, is `max μ⁺ θ` for infinite `μ, θ`. -/
theorem forward_transversal_iff (μ θ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hθ : ℵ₀ ≤ θ) (twoSided : Bool) :
    ForwardTransversalProperty μ θ κ twoSided ↔ μ < κ ∧ θ ≤ κ := by
  constructor
  · intro h
    classical
    let I := θ.ord.ToType
    have hI : #I = θ := mk_ord_toType _
    have hμκ : μ < κ := by
      by_contra hn
      have hκ : κ ≤ μ := le_of_not_gt hn
      let W := labelBlock I μ
      let c : Sym2 (I × μ.ord.ToType) → ℕ := fun _ => 0
      have hsmall (i j : I) :
          ∀ x ∈ W j, #({y : I × μ.ord.ToType | y ∈ W i ∧ c s(y, x) = 0} : Set _) ≤ μ := by
        intro x hx
        exact (mk_le_mk_of_subset (show {y : I × μ.ord.ToType |
          y ∈ W i ∧ c s(y, x) = 0} ⊆ W i from fun _ hy => hy.1)).trans
          (labelBlock_card I μ i).le
      obtain ⟨g, _, _, hg⟩ := h _ W c
        (fun i => hκ.trans (labelBlock_card I μ i).ge)
        (labelBlock_disjoint I μ) (fun i j _ => hsmall i j)
      have hnI : #(ℕ) ≤ #I := by simpa only [Cardinal.mk_nat, hI] using hθ
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hnI
      have hne : e 0 ≠ e 1 := fun he => Nat.zero_ne_one (e.injective he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hg (e 0) (e 1) hlt rfl
      · exact hg (e 1) (e 0) hgt rfl
    refine ⟨hμκ, ?_⟩
    let W := labelBlock I κ
    let c : Sym2 (I × κ.ord.ToType) → ℕ :=
      Sym2.lift ⟨fun x y => if x.2 = y.2 then 0 else 1,
        fun x y => by simp [eq_comm]⟩
    have hc (x y : I × κ.ord.ToType) :
        c s(x, y) = if x.2 = y.2 then 0 else 1 := rfl
    have hsmall (i j : I) :
        ∀ x ∈ W j, #({y : I × κ.ord.ToType | y ∈ W i ∧ c s(y, x) = 0} : Set _) ≤ μ := by
      intro x hx
      have hs : {y : I × κ.ord.ToType | y ∈ W i ∧ c s(y, x) = 0} ⊆
          ({(i, x.2)} : Set (I × κ.ord.ToType)) := by
        intro y hy
        have hfirst : y.1 = i := hy.1
        have hsecond : y.2 = x.2 := by
          have hz := hy.2
          rw [hc] at hz
          by_contra hn
          simp [hn] at hz
        exact Set.mem_singleton_iff.mpr (Prod.ext hfirst hsecond)
      exact (mk_le_mk_of_subset hs).trans
        (by rw [mk_singleton]; exact (show (1 : Cardinal) ≤ ℵ₀ by simp).trans hμ)
    obtain ⟨g, _, _, hg⟩ := h _ W c
      (fun i => (labelBlock_card I κ i).ge)
      (labelBlock_disjoint I κ) (fun i j _ => hsmall i j)
    have hinj : Function.Injective (fun i : I => (g i).2) := by
      intro i j he
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hg i j hlt (by rw [hc, if_pos he])
      · exact hg j i hgt (by rw [hc, if_pos he.symm])
    have hle := Cardinal.mk_le_of_injective hinj
    rwa [hI, mk_ord_toType] at hle
  · rintro ⟨hμκ, hθκ⟩ V W c hW hdis hsmall
    refine positive_transversal_forward_local μ W c ?_ hdis ?_
    · intro i
      have hi : #(Set.Iio i) < θ := Erdos1218.EHR.mk_Iio_toType_lt i
      let ν := max (#(Set.Iio i)) μ
      have hν : ν < κ := max_lt (hi.trans_le hθκ) hμκ
      have hνinf : ℵ₀ ≤ ν := hμ.trans (le_max_right _ _)
      calc #(Set.Iio i) * μ ≤ ν * ν := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
        _ = ν := mul_eq_self hνinf
        _ < #(W i) := hν.trans_le (hW i)
    · intro i j hij
      apply hsmall i j
      cases twoSided <;> simp [hij, ne_of_gt hij]

/-- Every local positive-transversal question reduces to two colors
without changing the zero-neighborhoods. -/
theorem forward_binary_iff (μ θ κ : Cardinal.{0}) (twoSided : Bool) :
    ForwardTransversalProperty μ θ κ twoSided ↔
      BinaryForwardTransversalProperty μ θ κ twoSided := by
  constructor
  · intro h V W c _ hW hdis hsmall
    exact h V W c hW hdis hsmall
  · intro h V W c hW hdis hsmall
    classical
    let d : Sym2 V → ℕ := fun p => if c p = 0 then 0 else 1
    have hz (p : Sym2 V) : d p = 0 ↔ c p = 0 := by
      by_cases hc : c p = 0 <;> simp [d, hc]
    have hd (p : Sym2 V) : d p ≤ 1 := by
      by_cases hc : c p = 0 <;> simp [d, hc]
    have hb (i j : θ.ord.ToType) (hij : if twoSided then i ≠ j else j < i)
        (x : V) (hx : x ∈ W j) :
        #({y : V | y ∈ W i ∧ d s(y, x) = 0} : Set V) ≤ μ := by
      simpa only [hz] using hsmall i j hij x hx
    obtain ⟨g, hgi, hgw, hgp⟩ := h V W d hd hW hdis hb
    exact ⟨g, hgi, hgw, fun i j hij hzero => hgp i j hij ((hz _).mpr hzero)⟩

/-- One early block can be exhausted by the later blocks, even with
backward forbidden neighborhoods of size one. The labels of every block
are the indices strictly above the distinguished index. -/
theorem backward_star_obstruction {I : Type} [LinearOrder I] (a : I) :
    ∃ (W : I → Set (I × Set.Ioi a)) (c : Sym2 (I × Set.Ioi a) → ℕ),
      (∀ i, #(W i) = #(Set.Ioi a)) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i j, i < j → ∀ x ∈ W j,
        #({y : I × Set.Ioi a | y ∈ W i ∧ c s(y, x) = 0} : Set _) ≤ 1) ∧
      ¬ ∃ f : I → I × Set.Ioi a, (∀ i, f i ∈ W i) ∧
        ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  classical
  let V := I × Set.Ioi a
  let W (i : I) : Set V := {x | x.1 = i}
  let bad (x y : V) : Prop :=
    (x.1 = a ∧ (x.2 : I) = y.1) ∨ (y.1 = a ∧ (y.2 : I) = x.1)
  let c : Sym2 V → ℕ :=
    Sym2.lift ⟨fun x y => if bad x y then 0 else 1,
      fun x y => by simp [bad, or_comm]⟩
  have hc (x y : V) : c s(x, y) = if bad x y then 0 else 1 := rfl
  have hzero (x y : V) (h : c s(x, y) = 0) : bad x y := by
    by_contra hn
    simp [hc, hn] at h
  refine ⟨W, c, ?_, ?_, ?_, ?_⟩
  · intro i
    let e : W i ≃ Set.Ioi a :=
      { toFun := fun x => x.1.2
        invFun := fun l => ⟨(i, l), rfl⟩
        left_inv := by
          rintro ⟨⟨j, l⟩, hj⟩
          change j = i at hj
          subst j
          rfl
        right_inv := fun _ => rfl }
    exact mk_congr e
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij ((show x.1 = i from hi).symm.trans (show x.1 = j from hj))
  · intro i j hij x hx
    let S : Set V := {y | y ∈ W i ∧ c s(y, x) = 0}
    have hlabel (y : S) : (y.1.2 : I) = j := by
      have hi : y.1.1 = i := y.2.1
      have hj : x.1 = j := hx
      rcases hzero y.1 x y.2.2 with h | h
      · exact h.2.trans hj
      · have hlt : a < (x.2 : I) := x.2.2
        have hai : a < i := by simpa only [h.2, hi] using hlt
        have hja : j = a := hj.symm.trans h.1
        exact (lt_irrefl a (hai.trans (hja ▸ hij))).elim
    have hinj : Function.Injective (fun _ : S => ()) := by
      intro y z _
      apply Subtype.ext
      apply Prod.ext
      · exact (show y.1.1 = i from y.2.1).trans
          (show z.1.1 = i from z.2.1).symm
      · exact Subtype.ext ((hlabel y).trans (hlabel z).symm)
    simpa using (mk_le_of_injective hinj)
  · rintro ⟨f, hf, hp⟩
    let j : I := (f a).2
    have haj : a < j := (f a).2.2
    have hbad : bad (f a) (f j) :=
      Or.inl ⟨hf a, (show (f j).1 = j from hf j).symm⟩
    exact hp a j haj (by rw [hc, if_pos hbad])

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.positive_transversal_forward_local
#print axioms Erdos1168.TransversalSharpness.forward_transversal_iff
#print axioms Erdos1168.TransversalSharpness.forward_binary_iff

#print axioms Erdos1168.TransversalSharpness.backward_star_obstruction
