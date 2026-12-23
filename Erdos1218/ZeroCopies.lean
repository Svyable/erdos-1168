module

public import Erdos1218.LargeFiberReduction

/-! # Zero neighbours copying countable traces -/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Erdos1168.RainbowClique

namespace Erdos1168.ZeroCopies

variable {V : Type}

private abbrev C : Cardinal.{0} := 2 ^ ℵ₀

private theorem closed_pool (a : V) (F : (ℕ → V) → (ℕ → ℕ) → V) :
    ∃ P : Set V, a ∈ P ∧ #P ≤ C ∧
      ∀ t : ℕ → V, (∀ i, t i ∈ P) → ∀ b, F t b ∈ P := by
  classical
  let J := (Order.succ ℵ₀ : Cardinal.{0}).ord.ToType
  have hC : ℵ₀ < C := cantor _
  have hj : #J ≤ C := (mk_ord_toType _).le.trans (Order.succ_le_iff.mpr hC)
  let prev (j : J) (p : ∀ i : J, i < j → Set V) :=
    insert a (⋃ i : Iio j, p i.1 i.2)
  let stage (S : Set V) := range (fun v : (ℕ → S) × (ℕ → ℕ) => F (fun i => v.1 i) v.2)
  let step (j : J) (p : ∀ i : J, i < j → Set V) := stage (prev j p)
  let P : J → Set V := wellFounded_lt.fix step
  have hp (j : J) : P j = stage (prev j (fun i _ => P i)) :=
    WellFounded.fix_eq wellFounded_lt step j
  have bound {I : Type} (hI : #I ≤ C) (p : I → Set V) (h : ∀ i, #(p i) ≤ C) :
      #(insert a (⋃ i, p i) : Set V) ≤ C := by
    rw [show insert a (⋃ i, p i) = (⋃ i, p i) ∪ {a} by ext; simp]
    refine (mk_union_le _ _).trans ?_
    rw [mk_singleton]
    have hu := (mk_iUnion_le_mul p h).trans ((mul_le_mul' hI le_rfl).trans (mul_eq_self hC.le).le)
    exact (add_le_add hu (one_lt_aleph0.le.trans hC.le)).trans (add_eq_self hC.le).le
  have pow {X : Type} (h : #X ≤ C) : #(ℕ → X) ≤ C := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
    exact (power_le_power_right h).trans (by unfold C; rw [← power_mul, mul_eq_self le_rfl])
  have small (j : J) : #(P j) ≤ C := by
    refine wellFounded_lt.induction (C := fun j => #(P j) ≤ C) j ?_
    intro j ih
    rw [hp]
    have hs : #(prev j (fun i _ => P i)) ≤ C :=
      bound ((mk_set_le (Iio j)).trans hj) _ (fun i => ih i.1 i.2)
    refine mk_range_le.trans ?_
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (pow hs) (pow (mk_nat.le.trans hC.le))).trans (mul_eq_self hC.le).le
  refine ⟨insert a (⋃ j, P j),mem_insert _ _,bound hj P small,?_⟩
  intro t ht b
  have : Infinite J := aleph0_le_mk_iff.mp ((Order.le_succ _).trans (mk_ord_toType _).ge)
  have idx (n : ℕ) : ∃ j : J, t n = a ∨ t n ∈ P j := by
    rcases ht n with h | h
    · exact ⟨Classical.arbitrary J,Or.inl h⟩
    obtain ⟨j,hj'⟩ := mem_iUnion.mp h
    exact ⟨j,Or.inr hj'⟩
  choose u hu using idx
  have above : ∃ j : J, ∀ i, u i < j := by
    by_contra! hh
    have co : IsCofinal (range u) := fun j => by
      obtain ⟨i,hi⟩ := hh j
      exact ⟨u i,mem_range_self _,le_of_not_gt hi⟩
    have h := (Order.cof_le co).trans (mk_range_le.trans mk_nat.le)
    rw [Ordinal.cof_toType, (isRegular_succ le_rfl).cof_ord] at h
    exact (Order.lt_succ _).not_ge h
  obtain ⟨j,hj'⟩ := above
  refine Or.inr (mem_iUnion.mpr ⟨j,?_⟩)
  rw [hp]
  have mem (i : ℕ) : t i ∈ prev j (fun k _ => P k) :=
    (hu i).imp_right fun h => mem_iUnion.mpr ⟨⟨u i,hj' i⟩,h⟩
  exact ⟨(fun i => ⟨t i,mem i⟩,b),rfl⟩

/-- Every outsider can be copied inside the same pool of size at most continuum,
on arbitrary countable tests. The copy avoids the test and is joined to
the outsider in colour zero. -/
theorem zero_copies (c : Sym2 V → ℕ) (ht : NoPositiveTriangle c) (a : V) :
    ∃ P : Set V, a ∈ P ∧ #P ≤ 2 ^ ℵ₀ ∧
      ∀ y ∉ P, ∀ D ⊆ P, Set.Countable D →
        ∃ x ∈ P, x ∉ D ∧ c s(x,y) = 0 ∧ ∀ d ∈ D, c s(d,x) = c s(d,y) := by
  classical
  let copy (t : ℕ → V) (b : ℕ → ℕ) (x : V) :=
    x ∉ range t ∧ ∀ i, c s(t i,x) = b i
  let F (t : ℕ → V) (b : ℕ → ℕ) :=
    if h : ∃ x, copy t b x then h.choose else a
  obtain ⟨P,ha,hp,closed⟩ := closed_pool a F
  refine ⟨P,ha,hp,?_⟩
  intro y hy D hd hc
  have reps (n : ℕ) : ∃ z ∈ P, (∃ w ∈ P, c s(w,y) = n+1) → c s(z,y) = n+1 := by
    by_cases h : ∃ w ∈ P, c s(w,y) = n+1
    · obtain ⟨w,hw,e⟩ := h
      exact ⟨w,hw,fun _ => e⟩
    exact ⟨a,ha,fun h' => (h h').elim⟩
  choose z hz he using reps
  obtain ⟨t,eq⟩ := (hc.union (countable_range z)).exists_eq_range
    ⟨z 0, Or.inr (mem_range_self _)⟩
  have sub : range t ⊆ P := eq ▸ union_subset hd (range_subset_iff.mpr hz)
  let b (i : ℕ) := c s(t i,y)
  have poss : ∃ x, copy t b x := ⟨y,fun h => hy (sub h),fun _ => rfl⟩
  let x := F t b
  have hx : x ∈ P := closed t (fun i => sub (mem_range_self i)) b
  have ok : copy t b x := by
    unfold x F
    rw [dite_eq_left poss]
    exact poss.choose_spec
  have outside : x ∉ D ∪ range z := fun h => ok.1 (eq ▸ h)
  have agree (d : V) (h : d ∈ D ∪ range z) : c s(d,x) = c s(d,y) := by
    rw [eq] at h
    obtain ⟨i,rfl⟩ := h
    exact ok.2 i
  refine ⟨x,hx,fun h => outside (Or.inl h),?_,fun d h => agree d (Or.inl h)⟩
  cases e : c s(x,y) with
  | zero => rfl
  | succ n =>
    have h := he n ⟨x,hx,e⟩
    have inTest : z n ∈ D ∪ range z := Or.inr (mem_range_self _)
    exact (ht n (z n) x y (fun q => outside (q ▸ inTest))
      (fun q => hy (q ▸ hz n)) (fun q => hy (q ▸ hx))
      ((agree _ inTest).trans h) h e).elim

/-- A single pool supplies uncountable zero cliques of copies. The test
can be chosen after both the pool and the outside vertex are known. -/
theorem zero_copy_cliques (c : Sym2 V → ℕ) (ht : NoPositiveTriangle c) (a : V) :
    ∃ P : Set V, a ∈ P ∧ #P ≤ 2 ^ ℵ₀ ∧
      ∀ y ∉ P, ∀ D ⊆ P, Set.Countable D →
        ∃ Z ⊆ P \ D, ℵ₀ < #Z ∧ ZeroOn c Z ∧
          ∀ x ∈ Z, c s(x,y) = 0 ∧ ∀ d ∈ D, c s(d,x) = c s(d,y) := by
  obtain ⟨P,ha,hp,copies⟩ := zero_copies c ht a
  refine ⟨P,ha,hp,?_⟩
  intro y hy D hd hc
  let R := {x ∈ P \ D | c s(x,y) = 0 ∧ ∀ d ∈ D, c s(d,x) = c s(d,y)}
  obtain ⟨Z,hz,hzero,dom⟩ := exists_zero_cover c R
  refine ⟨Z,fun _ h => (hz h).1,?_,hzero,fun _ h => (hz h).2⟩
  by_contra! small
  have count : Set.Countable Z := Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp small)
  obtain ⟨x,hx,out,hxy,agree⟩ := copies y hy (D ∪ Z)
    (union_subset hd (fun _ h => (hz h).1.1)) (hc.union count)
  have hr : x ∈ R :=
    ⟨⟨hx,fun h => out (Or.inl h)⟩,hxy,fun d h => agree d (Or.inl h)⟩
  obtain ⟨z,h,n,hn⟩ := dom x hr (fun h => out (Or.inr h))
  exact Nat.succ_ne_zero n (hn.2.2.symm.trans ((agree z (Or.inr h)).trans (hz h).2.1))

/-- In particular a complete positive subgraph has at most continuum
many vertices, even without any assumption on cardinal arithmetic. -/
theorem complete_bound (c : Sym2 V → ℕ) (ht : NoPositiveTriangle c)
    (pos : ∀ x y, x ≠ y → c s(x,y) ≠ 0) : #V ≤ 2 ^ ℵ₀ := by
  by_contra! big
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans ((cantor _).trans big)).ne'
  obtain ⟨P,_,hp,copies⟩ := zero_copies c ht a
  have sub : (univ : Set V) ⊆ P := by
    intro y _
    by_contra hy
    obtain ⟨x,hx,_,e,_⟩ := copies y hy ∅ (empty_subset _) countable_empty
    exact pos x y (fun h => hy (h ▸ hx)) e
  exact big.not_ge (mk_univ.ge.trans ((mk_le_mk_of_subset sub).trans hp))

end Erdos1168.ZeroCopies

#print axioms Erdos1168.ZeroCopies.zero_copies
#print axioms Erdos1168.ZeroCopies.zero_copy_cliques
#print axioms Erdos1168.ZeroCopies.complete_bound
