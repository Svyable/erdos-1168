module

public import Erdos1218.TransversalThreshold

/-! A directional dichotomy for independent transversals of well-ordered
block families, separating backward-only from two-sided bounds. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- Universal independent transversal property for well-ordered block families
of cardinality at most `μ`. With `twoSided = false` only backward zero
neighborhoods are bounded; with `true` both directions are bounded.
Colors are arbitrary natural numbers, and zero is the forbidden color. -/
def OrderedTransversalProperty (μ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I], #I ≤ μ →
    ∀ (V : Type) (W : I → Set V) (c : Sym2 V → ℕ),
      (∀ i, κ ≤ #(W i)) →
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
      (∀ i j, (if twoSided then i ≠ j else i < j) → ∀ x ∈ W j,
        #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
      ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
        ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- The exact universal bound for one-sided neighborhoods. -/
theorem ordered_transversal_one_sided_iff (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    OrderedTransversalProperty μ κ false ↔ Order.succ μ < κ := by
  constructor
  · intro h
    have hcount : CountableTransversalProperty μ κ := by
      intro V W c hW hdis hsmall
      have hI : #(ℕ) ≤ μ := by simpa only [Cardinal.mk_nat] using hμ
      exact h ℕ hI V W c hW hdis (by simpa using hsmall)
    exact (countable_transversal_iff μ κ hμ).mp hcount
  · intro h I _ _ hI V W c hW hdis hsmall
    exact Erdos1168.Obstruction.positive_transversal μ hμ hI W
      (fun i => h.trans_le (hW i)) hdis c (by simpa using hsmall)

/-- A direct well-founded greedy selection. The extra directional bound lets
us avoid all earlier selections while choosing from the current block. -/
theorem positive_transversal_two_sided
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, μ < #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, i ≠ j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  classical
  let bad (i : I) (prev : ∀ j, j < i → W j) : Set V :=
    ⋃ j : Set.Iio i, {x : V | x ∈ W i ∧ c s(x, (prev j.1 j.2).1) = 0}
  have hbad (i : I) (prev : ∀ j, j < i → W j) : #(bad i prev) ≤ μ := by
    have hindex : #(Set.Iio i) ≤ μ :=
      (Cardinal.mk_le_of_injective (f := fun j : Set.Iio i => j.1)
        Subtype.val_injective).trans hI
    exact (Erdos1218.EHR.mk_iUnion_le_mul _ (fun j =>
      hsmall i j.1 (ne_of_gt j.2) (prev j.1 j.2).1 (prev j.1 j.2).2)).trans
        ((mul_le_mul' hindex le_rfl).trans (mul_eq_self hμ).le)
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

/-- With two-sided neighborhood bounds the exact threshold drops by one
successor cardinal. -/
theorem ordered_transversal_two_sided_iff (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    OrderedTransversalProperty μ κ true ↔ μ < κ := by
  constructor
  · intro h
    by_contra hn
    have hκ : κ ≤ μ := le_of_not_gt hn
    classical
    let V := ℕ × μ.ord.ToType
    let W (i : ℕ) : Set V := {x | x.1 = i}
    let c : Sym2 V → ℕ := fun _ => 0
    have hcard (i : ℕ) : #(W i) = μ := by
      let e : W i ≃ μ.ord.ToType :=
        { toFun := fun x => x.1.2
          invFun := fun a => ⟨(i, a), rfl⟩
          left_inv := by
            rintro ⟨⟨j, a⟩, hj⟩
            change j = i at hj
            subst j
            rfl
          right_inv := fun _ => rfl }
      exact (mk_congr e).trans (mk_ord_toType _)
    have hdis (i j : ℕ) (hij : i ≠ j) : Disjoint (W i) (W j) := by
      rw [Set.disjoint_left]
      intro x hi hj
      exact hij ((show x.1 = i from hi).symm.trans (show x.1 = j from hj))
    have hsmall (i j : ℕ) (_ : i ≠ j) (x : V) (_ : x ∈ W j) :
        #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ :=
      (mk_le_mk_of_subset (show {y : V | y ∈ W i ∧ c s(y, x) = 0} ⊆ W i
        from fun _ hy => hy.1)).trans (hcard i).le
    have hI : #(ℕ) ≤ μ := by simpa only [Cardinal.mk_nat] using hμ
    obtain ⟨g, _, _, hg⟩ := h ℕ hI V W c (fun i => hκ.trans (hcard i).ge)
      hdis (by simpa using hsmall)
    exact hg 0 1 (by decide) rfl
  · intro h I _ _ hI V W c hW hdis hsmall
    exact positive_transversal_two_sided μ hμ hI W c
      (fun i => h.trans_le (hW i)) hdis (by simpa using hsmall)

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.ordered_transversal_one_sided_iff
#print axioms Erdos1168.TransversalSharpness.positive_transversal_two_sided
#print axioms Erdos1168.TransversalSharpness.ordered_transversal_two_sided_iff
