module

public import Erdos1218.OrderedTransversalThreshold

/-! Parallel sparse-failure embeddings for backward-bounded transversals. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- A greedy embedding of successor-many labels into a large set, with
strictly fewer than `ρ` failed labels if each point forbids fewer than `ρ`.
The proof does not require regularity of `ρ`. -/
theorem exists_sparse_failure_embedding (ρ : Cardinal.{0}) (hρ : ℵ₀ ≤ ρ)
    {V : Type} (hV : Order.succ ρ ≤ #V)
    (bad : V → Set (Order.succ ρ).ord.ToType)
    (hbad : ∀ x, #(bad x) < ρ) :
    ∃ g : (Order.succ ρ).ord.ToType ↪ V,
      #({t | t ∈ bad (g t)} : Set (Order.succ ρ).ord.ToType) < ρ := by
  classical
  let L := (Order.succ ρ).ord.ToType
  let used (t : L) (prev : ∀ s : L, s < t → V) : Set V :=
    Set.range (fun s : Set.Iio t => prev s.1 s.2)
  have hused (t : L) (prev : ∀ s : L, s < t → V) : #(used t prev) ≤ ρ :=
    mk_range_le.trans (Order.lt_succ_iff.mp (Erdos1218.EHR.mk_Iio_toType_lt t))
  have fresh (t : L) (prev : ∀ s : L, s < t → V) :
      ∃ x : V, x ∉ used t prev := by
    by_contra! h
    have hs : (Set.univ : Set V) ⊆ used t prev := fun x _ => h x
    have hle := (mk_le_mk_of_subset hs).trans (hused t prev)
    rw [mk_univ] at hle
    exact (Order.lt_succ_of_le hle).not_ge hV
  let step (t : L) (prev : ∀ s : L, s < t → V) : V :=
    if h : ∃ x : V, x ∉ used t prev ∧ t ∉ bad x then h.choose
    else (fresh t prev).choose
  have step_fresh (t : L) (prev : ∀ s : L, s < t → V) :
      step t prev ∉ used t prev := by
    unfold step
    split
    · rename_i h
      exact h.choose_spec.1
    · exact (fresh t prev).choose_spec
  have step_good (t : L) (prev : ∀ s : L, s < t → V)
      (x : V) (hx : x ∉ used t prev) (ht : t ∈ bad (step t prev)) :
      t ∈ bad x := by
    by_contra hn
    have he : ∃ y : V, y ∉ used t prev ∧ t ∉ bad y := ⟨x, hx, hn⟩
    exact (show t ∉ bad (step t prev) by
      unfold step
      rw [dif_pos he]
      exact he.choose_spec.2) ht
  let g : L → V := wellFounded_lt.fix step
  have hg (t : L) : g t = step t (fun s _ => g s) :=
    WellFounded.fix_eq wellFounded_lt step t
  have hgf (t : L) : g t ∉ used t (fun s _ => g s) := by
    rw [hg t]
    exact step_fresh t (fun s _ => g s)
  have hlt (s t : L) (hst : s < t) : g s ≠ g t := by
    intro he
    apply hgf t
    exact ⟨⟨s, hst⟩, he⟩
  have hinj : Function.Injective g := by
    intro s t he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact hlt s t h he
    · exact hlt t s h he.symm
  let Fail : Set L := {t | t ∈ bad (g t)}
  refine ⟨⟨g, hinj⟩, ?_⟩
  change #Fail < ρ
  by_contra! hfail
  have hcard : #(ρ.ord.ToType) ≤ #Fail := by simpa only [mk_ord_toType] using hfail
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  let U : Set V := ⋃ a : ρ.ord.ToType, used (e a).1 (fun s _ => g s)
  have hU : #U ≤ ρ := by
    refine (Erdos1218.EHR.mk_iUnion_le_mul (fun a => used (e a).1 (fun s _ => g s))
      (fun a => hused (e a).1 (fun s _ => g s))).trans ?_
    rw [mk_ord_toType, mul_eq_self hρ]
  have hout : ∃ x : V, x ∉ U := by
    by_contra! h
    have hs : (Set.univ : Set V) ⊆ U := fun x _ => h x
    have hle := (mk_le_mk_of_subset hs).trans hU
    rw [mk_univ] at hle
    exact (Order.lt_succ_of_le hle).not_ge hV
  obtain ⟨x, hx⟩ := hout
  have he (a : ρ.ord.ToType) : (e a).1 ∈ bad x := by
    apply step_good (e a).1 (fun s _ => g s) x
    · intro hm
      exact hx (mem_iUnion.2 ⟨a, hm⟩)
    · rw [← hg]
      exact (e a).2
  let emb : ρ.ord.ToType → bad x := fun a => ⟨(e a).1, he a⟩
  have heinj : Function.Injective emb := by
    intro a b hab
    have h1 : (e a).1 = (e b).1 := congrArg (fun y => (emb y).1) hab
    exact e.injective (Subtype.ext h1)
  have hle := Cardinal.mk_le_of_injective heinj
  rw [mk_ord_toType] at hle
  exact (hbad x).not_ge hle

/-- Parallel partial transversals: a strict bound on each predecessor
cardinality suffices, even when the total number of blocks is `ρ`. -/
theorem backward_transversal_parallel
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (μ ρ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) (hμρ : μ < ρ)
    (hI : #I ≤ ρ) (hpred : ∀ i : I, #(Set.Iio i) < ρ)
    (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, Order.succ ρ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  classical
  have hρ : ℵ₀ ≤ ρ := hμ.trans hμρ.le
  let L := (Order.succ ρ).ord.ToType
  let bad (i : I) (prev : ∀ j : I, j < i → L ↪ W j) (x : W i) : Set L :=
    ⋃ j : Set.Iio i, {t : L | c s((prev j.1 j.2 t).1, x.1) = 0}
  have hbad (i : I) (prev : ∀ j : I, j < i → L ↪ W j) (x : W i) :
      #(bad i prev x) < ρ := by
    have hlocal (j : Set.Iio i) :
        #({t : L | c s((prev j.1 j.2 t).1, x.1) = 0} : Set L) ≤ μ := by
      let e : {t : L | c s((prev j.1 j.2 t).1, x.1) = 0} →
          {y : V | y ∈ W j.1 ∧ c s(y, x.1) = 0} :=
        fun t => ⟨(prev j.1 j.2 t.1).1, (prev j.1 j.2 t.1).2, t.2⟩
      have he : Function.Injective e := by
        intro a b hab
        apply Subtype.ext
        have h1 : (e a).1 = (e b).1 := congrArg Subtype.val hab
        exact (prev j.1 j.2).injective (Subtype.ext h1)
      exact (Cardinal.mk_le_of_injective he).trans (hsmall j.1 i j.2 x.1 x.2)
    let ν := max (#(Set.Iio i)) μ
    have hν : ν < ρ := max_lt (hpred i) hμρ
    have hνinf : ℵ₀ ≤ ν := hμ.trans (le_max_right _ _)
    calc #(bad i prev x) ≤ #(Set.Iio i) * μ :=
          Erdos1218.EHR.mk_iUnion_le_mul _ hlocal
      _ ≤ ν * ν := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = ν := mul_eq_self hνinf
      _ < ρ := hν
  let choose (i : I) (prev : ∀ j : I, j < i → L ↪ W j) : L ↪ W i :=
    (exists_sparse_failure_embedding ρ hρ (hW i) (bad i prev) (hbad i prev)).choose
  let g : ∀ i : I, L ↪ W i := wellFounded_lt.fix choose
  have hg (i : I) : g i = choose i (fun j _ => g j) :=
    WellFounded.fix_eq wellFounded_lt choose i
  let B (i : I) : Set L := {t | t ∈ bad i (fun j _ => g j) (g i t)}
  have hB (i : I) : #(B i) < ρ := by
    change #({t : L | t ∈ bad i (fun j _ => g j) (g i t)} : Set L) < ρ
    rw [hg i]
    exact (exists_sparse_failure_embedding ρ hρ (hW i)
      (bad i (fun j _ => g j)) (hbad i (fun j _ => g j))).choose_spec
  let U : Set L := ⋃ i, B i
  have hU : #U ≤ ρ :=
    (Erdos1218.EHR.mk_iUnion_le_mul _ (fun i => (hB i).le)).trans
      ((mul_le_mul' hI le_rfl).trans (mul_eq_self hρ).le)
  have ht : ∃ t : L, t ∉ U := by
    by_contra! h
    have hs : (Set.univ : Set L) ⊆ U := fun t _ => h t
    have hle := (mk_le_mk_of_subset hs).trans hU
    rw [mk_univ, mk_ord_toType] at hle
    exact (Order.lt_succ_of_le (le_refl ρ)).not_ge hle
  obtain ⟨t, ht⟩ := ht
  let f : I → V := fun i => (g i t).1
  have hf (i : I) : f i ∈ W i := (g i t).2
  refine ⟨f, ?_, hf, ?_⟩
  · intro i j he
    by_contra hn
    exact (Set.disjoint_left.mp (hdis i j hn)) (hf i) (he ▸ hf j)
  · intro i j hij hz
    apply ht
    refine mem_iUnion.2 ⟨j, ?_⟩
    change t ∈ bad j (fun k _ => g k) (g j t)
    exact mem_iUnion.2 ⟨⟨i, hij⟩, hz⟩

/-- For an initial-ordinal index family of size `θ`, backward-only
bounds suffice at the smaller cardinal `(max μ⁺ θ)⁺`. -/
theorem backward_transversal_sharper_upper
    (μ θ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hκ : Order.succ (max (Order.succ μ) θ) ≤ κ)
    (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, κ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  let ρ := max (Order.succ μ) θ
  have hμρ : μ < ρ := (Order.lt_succ_of_le (le_refl μ)).trans_le (le_max_left _ _)
  have hI : #(θ.ord.ToType) ≤ ρ := by rw [mk_ord_toType]; exact le_max_right _ _
  exact backward_transversal_parallel μ ρ hμ hμρ hI
    (fun i => (Erdos1218.EHR.mk_Iio_toType_lt i).trans_le (le_max_right _ _))
    W c (fun i => hκ.trans (hW i)) hdis hsmall

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.exists_sparse_failure_embedding
#print axioms Erdos1168.TransversalSharpness.backward_transversal_parallel
#print axioms Erdos1168.TransversalSharpness.backward_transversal_sharper_upper
