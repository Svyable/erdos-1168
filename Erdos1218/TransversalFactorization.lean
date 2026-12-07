module

public import Erdos1218.ForwardTransversalReduction

/-! Extension of prescribed partial transversals and exhaustive factorization. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- A compatible partial transversal on fewer than κ indices extends
to a full positive transversal when both directional bounds are <κ. -/
theorem positive_transversal_extend
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (κ μ ν : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (hμ : μ < κ) (hν : ν < κ)
    (hpred : ∀ i : I, #(Set.Iio i) < κ)
    (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, κ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hback : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ)
    (hfor : ∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν)
    (S : Set I) (hS : #S < κ) (p : ∀ i : S, W i.1)
    (hp : ∀ i j : S, i.1 < j.1 → c s((p i).1,(p j).1) ≠ 0) :
    ∃ f : ∀ i : I, W i,
      (∀ i : S, f i.1 = p i) ∧
      ∀ i j, i < j → c s((f i).1,(f j).1) ≠ 0 := by
  classical
  let J := {i : I // i ∉ S}
  let δ := max μ ν
  have hδ : δ < κ := max_lt hμ hν
  let bad (i : J) : Set V :=
    ⋃ j : S, {x : V | x ∈ W i.1 ∧ c s(x,(p j).1) = 0}
  have hbad (i : J) : #(bad i) < κ := by
    have hlocal (j : S) :
        #({x : V | x ∈ W i.1 ∧ c s(x,(p j).1) = 0} : Set V) ≤ δ := by
      have hne : i.1 ≠ j.1 := fun h => i.2 (h ▸ j.2)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hback i.1 j.1 h (p j).1 (p j).2).trans (le_max_left _ _)
      · exact (hfor i.1 j.1 h (p j).1 (p j).2).trans (le_max_right _ _)
    exact (Erdos1218.EHR.mk_iUnion_le_mul _ hlocal).trans_lt
      (Cardinal.mul_lt_of_lt hκ hS hδ)
  let U (i : J) : Set V := W i.1 \ bad i
  have hsub (i : J) : U i ⊆ W i.1 := Set.sdiff_subset
  have hsize (i : J) : κ ≤ #(U i) := by
    change κ ≤ #((W i.1 \ bad i) : Set V)
    rw [Cardinal.mk_sdiff_eq_left (Cardinal.aleph0_le_mk_set.mp (hκ.trans (hW i.1)))
      ((hbad i).trans_le (hW i.1))]
    exact hW i.1
  have hdisU (i j : J) (hij : i ≠ j) : Disjoint (U i) (U j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    exact Set.disjoint_left.mp (hdis i.1 j.1 (fun h => hij (Subtype.ext h)))
      (hsub i hi) (hsub j hj)
  have hbudget (i : J) : #(Set.Iio i) * ν < #(U i) := by
    let e : Set.Iio i → Set.Iio i.1 := fun j => ⟨j.1.1,j.2⟩
    have he : Function.Injective e := by
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun j : Set.Iio i.1 => j.1) hab))
    have hi := (Cardinal.mk_le_of_injective he).trans_lt (hpred i.1)
    exact (Cardinal.mul_lt_of_lt hκ hi hν).trans_le (hsize i)
  have hforU (i j : J) (hij : j < i) (x : V) (hx : x ∈ U j) :
      #({y : V | y ∈ U i ∧ c s(y,x) = 0} : Set V) ≤ ν :=
    (mk_le_mk_of_subset (show {y : V | y ∈ U i ∧ c s(y,x) = 0} ⊆
      {y : V | y ∈ W i.1 ∧ c s(y,x) = 0} from fun _ hy => ⟨hsub i hy.1,hy.2⟩)).trans
      (hfor i.1 j.1 hij x (hsub j hx))
  obtain ⟨g, _, hg, hpos⟩ := positive_transversal_forward_local ν U c hbudget hdisU hforU
  let f (i : I) : W i := if hi : i ∈ S then p ⟨i,hi⟩
    else ⟨g ⟨i,hi⟩, hsub ⟨i,hi⟩ (hg ⟨i,hi⟩)⟩
  have havoid (i : J) (j : S) : c s(g i,(p j).1) ≠ 0 := by
    intro hz
    exact (hg i).2 (mem_iUnion.2 ⟨j,hsub i (hg i),hz⟩)
  refine ⟨f, ?_, ?_⟩
  · intro i
    simp [f,i.2]
  · intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa only [f,dif_pos hi,dif_pos hj] using hp ⟨i,hi⟩ ⟨j,hj⟩ hij
    · simp only [f,dif_pos hi,dif_neg hj]
      rw [Sym2.eq_swap]
      exact havoid ⟨j,hj⟩ ⟨i,hi⟩
    · simpa only [f,dif_neg hi,dif_pos hj] using havoid ⟨i,hi⟩ ⟨j,hj⟩
    · simpa only [f,dif_neg hi,dif_neg hj] using hpos ⟨i,hi⟩ ⟨j,hj⟩ hij

/-- Strong coloring (a partition into independent transversals) for
equal-sized disjoint blocks. Every vertex occurs at exactly one label
within its block. The proof works for singular κ. -/
theorem positive_transversal_factorization
    (κ μ ν θ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (hμ : μ < κ) (hν : ν < κ) (hθ : θ ≤ κ)
    (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, #(W i) = κ)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hback : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ)
    (hfor : ∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν) :
    ∃ f : κ.ord.ToType → ∀ i : θ.ord.ToType, W i,
      (∀ i, Function.Bijective (fun t => f t i)) ∧
      ∀ t i j, i < j → c s((f t i).1,(f t j).1) ≠ 0 := by
  classical
  let I := θ.ord.ToType
  let L := κ.ord.ToType
  let D := Σ i : I, W i
  have hDL : #D ≤ #L := by
    have he (i : I) : Nonempty (W i ↪ L) := by
      apply (Cardinal.le_def _ _).mp
      rw [hW i,mk_ord_toType]
    let e (i : I) : W i ↪ L := (he i).some
    let emb : D → I × L := fun x => (x.1,e x.1 x.2)
    have hinj : Function.Injective emb := by
      intro a b hab
      rcases a with ⟨i,x⟩
      rcases b with ⟨j,y⟩
      have hij : i = j := congrArg Prod.fst hab
      subst j
      have hh : e i x = e i y := congrArg Prod.snd hab
      exact congrArg (Sigma.mk i) ((e i).injective hh)
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod,mk_ord_toType,mk_ord_toType]
    simpa only [Cardinal.lift_id] using (mul_le_mul' hθ (le_refl κ)).trans (mul_eq_self hκ).le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hDL
  let used (t : L) (prev : ∀ s : L, s < t → (∀ i : I, W i)) (i : I) : Set V :=
    Set.range (fun s : Set.Iio t => (prev s.1 s.2 i).1)
  let U (t : L) (prev : ∀ s : L, s < t → (∀ i : I, W i)) (i : I) : Set V :=
    W i \ used t prev i
  have hused (t : L) (prev : ∀ s : L, s < t → (∀ i : I, W i)) (i : I) :
      #(used t prev i) < κ := mk_range_le.trans_lt (Erdos1218.EHR.mk_Iio_toType_lt t)
  have fresh (t : L) (prev : ∀ s : L, s < t → (∀ i : I, W i)) :
      ∃ f : ∀ i : I, W i,
        (∀ i, (f i).1 ∉ used t prev i) ∧
        (∀ i j, i < j → c s((f i).1,(f j).1) ≠ 0) ∧
        ∀ d : D, e d = t → d.2.1 ∉ used t prev d.1 → f d.1 = d.2 := by
    have hsize (i : I) : κ ≤ #(U t prev i) := by
      change κ ≤ #((W i \ used t prev i) : Set V)
      rw [Cardinal.mk_sdiff_eq_left
        (Cardinal.aleph0_le_mk_set.mp (hκ.trans (hW i).ge))
        ((hused t prev i).trans_le (hW i).ge),hW i]
    have hsub (i : I) : U t prev i ⊆ W i := Set.sdiff_subset
    have hdisU (i j : I) (hij : i ≠ j) : Disjoint (U t prev i) (U t prev j) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact Set.disjoint_left.mp (hdis i j hij) (hsub i hx) (hsub j hy)
    have hbackU (i j : I) (hij : i < j) (x : V) (hx : x ∈ U t prev j) :
        #({y : V | y ∈ U t prev i ∧ c s(y,x) = 0} : Set V) ≤ μ :=
      (mk_le_mk_of_subset (show {y : V | y ∈ U t prev i ∧ c s(y,x) = 0} ⊆
        {y : V | y ∈ W i ∧ c s(y,x) = 0} from fun _ hy => ⟨hsub i hy.1,hy.2⟩)).trans
        (hback i j hij x (hsub j hx))
    have hforU (i j : I) (hij : j < i) (x : V) (hx : x ∈ U t prev j) :
        #({y : V | y ∈ U t prev i ∧ c s(y,x) = 0} : Set V) ≤ ν :=
      (mk_le_mk_of_subset (show {y : V | y ∈ U t prev i ∧ c s(y,x) = 0} ⊆
        {y : V | y ∈ W i ∧ c s(y,x) = 0} from fun _ hy => ⟨hsub i hy.1,hy.2⟩)).trans
        (hfor i j hij x (hsub j hx))
    have pred (i : I) : #(Set.Iio i) < κ :=
      (Erdos1218.EHR.mk_Iio_toType_lt i).trans_le hθ
    by_cases hit : ∃ d : D, e d = t ∧ d.2.1 ∉ used t prev d.1
    · obtain ⟨d,hd,hfresh⟩ := hit
      let S : Set I := {d.1}
      have hS : #S < κ := by
        change #({d.1} : Set I) < κ
        rw [mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le hκ
      let p (i : S) : U t prev i.1 := by
        have hi : i.1 = d.1 := Set.mem_singleton_iff.mp i.2
        rw [hi]
        exact ⟨d.2.1,d.2.2,hfresh⟩
      have hp (i j : S) (hij : i.1 < j.1) :
          c s((p i).1,(p j).1) ≠ 0 := by
        have hi : i.1 = d.1 := Set.mem_singleton_iff.mp i.2
        have hj : j.1 = d.1 := Set.mem_singleton_iff.mp j.2
        exact (lt_irrefl d.1 (by simpa only [hi,hj] using hij)).elim
      obtain ⟨g,hg,hpos⟩ := positive_transversal_extend κ μ ν hκ hμ hν pred
        (U t prev) c hsize hdisU hbackU hforU S hS p hp
      let f (i : I) : W i := ⟨(g i).1,hsub i (g i).2⟩
      refine ⟨f, fun i => (g i).2.2, hpos, ?_⟩
      intro d' hd' _
      have heq : d' = d := e.injective (hd'.trans hd.symm)
      subst d'
      apply Subtype.ext
      have hh := congrArg Subtype.val (hg ⟨d.1,Set.mem_singleton _⟩)
      exact hh
    · let S : Set I := ∅
      have hS : #S < κ := by
        change #(∅ : Set I) < κ
        simpa using (Cardinal.aleph0_pos.trans_le hκ : 0 < κ)
      let p (i : S) : U t prev i.1 := (Set.notMem_empty i.1 i.2).elim
      obtain ⟨g,_,hpos⟩ := positive_transversal_extend κ μ ν hκ hμ hν pred
        (U t prev) c hsize hdisU hbackU hforU S hS p
        (fun i _ _ => (Set.notMem_empty i.1 i.2).elim)
      let f (i : I) : W i := ⟨(g i).1,hsub i (g i).2⟩
      exact ⟨f,fun i => (g i).2.2,hpos,fun d hd hf => (hit ⟨d,hd,hf⟩).elim⟩
  let step (t : L) (prev : ∀ s : L, s < t → (∀ i : I, W i)) : ∀ i : I, W i :=
    (fresh t prev).choose
  let f : L → ∀ i : I, W i := wellFounded_lt.fix step
  have hf (t : L) : f t = step t (fun s _ => f s) :=
    WellFounded.fix_eq wellFounded_lt step t
  have hs (t : L) :
      (∀ i, (f t i).1 ∉ used t (fun s _ => f s) i) ∧
      (∀ i j, i < j → c s((f t i).1,(f t j).1) ≠ 0) ∧
      ∀ d : D, e d = t → d.2.1 ∉ used t (fun s _ => f s) d.1 → f t d.1 = d.2 := by
    rw [hf t]
    exact (fresh t (fun s _ => f s)).choose_spec
  refine ⟨f, ?_,fun t => (hs t).2.1⟩
  intro i
  constructor
  · intro s t he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (hs t).1 i ⟨⟨s,h⟩,congrArg Subtype.val he⟩
    · exact (hs s).1 i ⟨⟨t,h⟩,congrArg Subtype.val he.symm⟩
  · intro x
    let d : D := ⟨i,x⟩
    let t : L := e d
    by_cases h : x.1 ∈ used t (fun s _ => f s) i
    · obtain ⟨s,hs'⟩ := h
      exact ⟨s.1,Subtype.ext hs'⟩
    · exact ⟨t,(hs t).2.2 d rfl h⟩

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.positive_transversal_extend
#print axioms Erdos1168.TransversalSharpness.positive_transversal_factorization
