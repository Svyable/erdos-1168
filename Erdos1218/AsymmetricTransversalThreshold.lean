module

public import Erdos1218.ForwardTransversalReduction
public import Erdos1218.BackwardExactThreshold

/-! Exact thresholds for unequal bounds in the two directions. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- A uniform backward bound `μ` and forward bound `ν` for a family
of exactly `θ` blocks, each with cardinality at least `κ`. -/
def AsymmetricTransversalProperty (μ ν θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    (∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ ν) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0


/-- Exact-size thinning: if the forward bound is at least the required
block size, imposing it cannot change the universal backward guarantee. -/
theorem backward_of_asymmetric_of_le (μ ν θ κ : Cardinal.{0}) (hκν : κ ≤ ν)
    (h : AsymmetricTransversalProperty μ ν θ κ) :
    BackwardTransversalProperty μ θ κ := by
  classical
  intro V W c hW hdis hsmall
  have he (i : θ.ord.ToType) : Nonempty (κ.ord.ToType ↪ W i) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_ord_toType]
    exact hW i
  let e (i : θ.ord.ToType) : κ.ord.ToType ↪ W i := (he i).some
  let U (i : θ.ord.ToType) : Set V := Set.range (fun t => (e i t).1)
  have hsub (i : θ.ord.ToType) : U i ⊆ W i := by
    rintro _ ⟨t, rfl⟩
    exact (e i t).2
  have hcard (i : θ.ord.ToType) : #(U i) = κ := by
    have hinj : Function.Injective (fun t => (e i t).1) :=
      Subtype.val_injective.comp (e i).injective
    change #(Set.range (fun t => (e i t).1)) = κ
    rw [Cardinal.mk_range_eq _ hinj, mk_ord_toType]
  have hdisU (i j : θ.ord.ToType) (hij : i ≠ j) : Disjoint (U i) (U j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    exact Set.disjoint_left.mp (hdis i j hij) (hsub i hi) (hsub j hj)
  have hback (i j : θ.ord.ToType) (hij : i < j) (x : V) (hx : x ∈ U j) :
      #({y : V | y ∈ U i ∧ c s(y,x) = 0} : Set V) ≤ μ :=
    (mk_le_mk_of_subset (show {y : V | y ∈ U i ∧ c s(y,x) = 0} ⊆
      {y : V | y ∈ W i ∧ c s(y,x) = 0} from fun _ hy => ⟨hsub i hy.1, hy.2⟩)).trans
      (hsmall i j hij x (hsub j hx))
  have hfor (i j : θ.ord.ToType) (_ : j < i) (x : V) (_ : x ∈ U j) :
      #({y : V | y ∈ U i ∧ c s(y,x) = 0} : Set V) ≤ ν :=
    (mk_le_mk_of_subset (show {y : V | y ∈ U i ∧ c s(y,x) = 0} ⊆ U i
      from fun _ hy => hy.1)).trans ((hcard i).le.trans hκν)
  obtain ⟨g, hgi, hgw, hgp⟩ := h V U c (fun i => (hcard i).ge) hdisU hback hfor
  exact ⟨g, hgi, fun i => hsub i (hgw i), hgp⟩

/-- Exact asymmetric directional threshold: either the backward guarantee
or the forward guarantee suffices, and their minimum is optimal. -/
theorem asymmetric_transversal_iff (μ ν θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hθ : ℵ₀ ≤ θ) :
    AsymmetricTransversalProperty μ ν θ κ ↔
      (Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ) ∨
      (ν < κ ∧ θ ≤ κ) := by

  constructor
  · intro h
    have hone : ForwardTransversalProperty 1 θ κ true := by
      intro V W c hW hdis hsmall
      apply h V W c hW hdis
      · intro i j hij x hx
        exact (hsmall i j (by simpa using hij.ne) x hx).trans hμ
      · intro i j hij x hx
        exact (hsmall i j (by simpa using (ne_of_gt hij)) x hx).trans hν
    have hθκ := ((forward_transversal_positive_iff 1 θ κ le_rfl hθ true).mp hone).2
    by_cases hνκ : ν < κ
    · exact Or.inr ⟨hνκ,hθκ⟩
    · exact Or.inl ((backward_transversal_iff μ θ κ hμ hθ).mp
        (backward_of_asymmetric_of_le μ ν θ κ (le_of_not_gt hνκ) h))
  · rintro (hb | hf) V W c hW hdis hback hfor
    · exact ((backward_transversal_iff μ θ κ hμ hθ).mpr hb)
        V W c hW hdis hback
    · exact ((forward_transversal_positive_iff ν θ κ hν hθ false).mpr hf)
        V W c hW hdis (by simpa using hfor)

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.backward_of_asymmetric_of_le
#print axioms Erdos1168.TransversalSharpness.asymmetric_transversal_iff
