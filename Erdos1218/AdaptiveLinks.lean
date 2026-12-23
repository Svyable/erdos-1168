module

public import Erdos1218.PoolRefinement

/-! # Adaptive edge labels in the successor partition problem

A new row need only avoid matching the actual label of a base edge at
both ends. If the construction stops, the same legal history defeats
every next row at every unused vertex, in every slot.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Erdos1168.RainbowClique
open Erdos1168.DegreeProfile Erdos1168.LinkRefinement

namespace Erdos1168.AdaptiveLinks

structure Row where
  v : Vtx
  slot : Slot
  label : Vtx → ℕ

variable (g : Sym2 Vtx → ℕ)

/-- A single forbidden event at the two old indices. -/
def Clash (r : Vtx → Row) (y : Vtx) (k : Slot) (b : Vtx → ℕ) (n : ℕ)
    (x z : Vtx) : Prop :=
  (r x).slot = k ∧ (r z).slot = k ∧
  g s((r x).v,y) = n+1 ∧ g s((r z).v,y) = n+1 ∧ g s((r x).v,(r z).v) = n+1 ∧
  b x = (r z).label x ∧ b z = (r z).label x

def Legal (r : Vtx → Row) (j : Vtx) (u : Row) : Prop :=
  (∀ i < j, (r i).v ≠ u.v) ∧
  ∀ x z, x < z → z < j → ∀ n, ¬ Clash g r u.v u.slot u.label n x z

def Stuck (r : Vtx → Row) (j : Vtx) : Prop :=
  (∀ i < j, Legal g r i (r i)) ∧ ∀ u, ¬ Legal g r j u

private theorem run (extendRow : ∀ r j, ¬ Stuck g r j) :
    ∃ r, ∀ j, Legal g r j (r j) := by
  classical
  obtain ⟨k⟩ := mk_ne_zero_iff.mp ((mk_ord_toType (ℵ_ ω : Cardinal.{0})).trans_ne
    (aleph_pos _).ne')
  let past (j : Vtx) (p : ∀ i, i < j → Row) (i : Vtx) : Row :=
    if h : i < j then p i h else ⟨j,k,fun _ => 0⟩
  have pick (j : Vtx) (p : ∀ i, i < j → Row) :
      ∃ u, (∀ i < j, Legal g (past j p) i (past j p i)) → Legal g (past j p) j u := by
    by_cases h : ∀ i < j, Legal g (past j p) i (past j p i)
    · by_contra! bad
      exact extendRow _ _ ⟨h,fun u => (bad u).2⟩
    exact ⟨past j p j,fun e => (h e).elim⟩
  let step := fun j p => (pick j p).choose
  let r : Vtx → Row := wellFounded_lt.fix step
  refine ⟨r,?_⟩
  have transfer (i : Vtx) (u : Row) (s t : Vtx → Row) (eq : ∀ a < i, s a = t a)
      (h : Legal g s i u) : Legal g t i u := by
    constructor
    · intro a ha
      rw [← eq a ha]
      exact h.1 a ha
    · intro x z hx hz n
      unfold Clash
      rw [← eq x (hx.trans hz),← eq z hz]
      exact h.2 x z hx hz n
  intro j
  refine wellFounded_lt.induction (C := fun i => Legal g r i (r i)) j ?_
  intro i ih
  let p := fun a (_ : a < i) => r a
  have eq (a : Vtx) (ha : a < i) : past i p a = r a := by simp [past,ha,p]
  have he : r i = step i p := WellFounded.fix_eq wellFounded_lt step i
  rw [he]
  apply transfer i _ (past i p) r eq
  apply (pick i p).choose_spec
  intro a ha
  rw [eq a ha]
  exact transfer a _ r (past i p) (fun z hz => (eq z (hz.trans ha)).symm) (ih a ha)

private theorem finish (hit : ∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B)
    (r : Vtx → Row) (good : ∀ j, Legal g r j (r j)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  let v (i : Vtx) := (r i).v
  let q (i : Vtx) := (r i).slot
  let E (n : ℕ) (p : Sym2 Vtx) := g (Sym2.map v p) = n+1 ∧ (Sym2.map q p).IsDiag
  let f (_ : ℕ) (j i : Vtx) := (r j).label i
  have inj : Function.Injective v := by
    intro i j h
    rcases lt_trichotomy i j with he | he | he
    · exact ((good j).1 i he h).elim
    · exact he
    · exact ((good i).1 j he h.symm).elim
  have sorted (k : ℕ) {x z y : Vtx} (hx : x < z) (hz : z < y)
      (a : refined E f k s(x,z)) (b : refined E f k s(x,y))
      (d : refined E f k s(z,y)) : False := by
    obtain ⟨ha,la⟩ := refined_sorted E f hx a
    obtain ⟨hb,lb⟩ := refined_sorted E f (hx.trans hz) b
    obtain ⟨hd,ld⟩ := refined_sorted E f hz d
    exact (good y).2 x z hx hz k.unpair.1
      ⟨Sym2.mk_isDiag_iff.mp hb.2,Sym2.mk_isDiag_iff.mp hd.2,hb.1,hd.1,ha.1,
        lb.trans la.symm,ld.trans la.symm⟩
  apply CoordinateCollision.negative_of_cover _ (refined E f)
  · intro k x y z hxy hxz hyz a b d
    have flip {i j : Vtx} (h : refined E f k s(i,j)) : refined E f k s(j,i) := by
      rwa [Sym2.eq_swap]
    rcases lt_or_gt_of_ne hxy with u | u
    · rcases lt_or_gt_of_ne hyz with w | w
      · exact sorted k u w a b d
      rcases lt_or_gt_of_ne hxz with t | t
      · exact sorted k t w b a (flip d)
      · exact sorted k t u (flip b) (flip d) a
    · rcases lt_or_gt_of_ne hxz with t | t
      · exact sorted k u t (flip a) d b
      rcases lt_or_gt_of_ne hyz with w | w
      · exact sorted k w t d (flip a) (flip b)
      · exact sorted k w u (flip d) (flip b) (flip a)
  · intro A ha
    have size : #Slot < ℵ_ (ω + 1) := (mk_ord_toType _).trans_lt
      ((Order.lt_succ _).trans_eq succ_aleph_omega)
    obtain ⟨k,hk⟩ := exists_large_piece kappa_regular ha size
      (fun k => {i ∈ A | q i = k}) (fun i hi => mem_iUnion.mpr ⟨q i,hi,rfl⟩)
      (fun _ _ h => h.1)
    by_contra bad
    apply hit (v '' {i ∈ A | q i = k}) ((mk_image_eq inj).trans hk)
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne
    by_contra ne
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have e : E n s(i,j) := ⟨hn,Sym2.mk_isDiag_iff.mpr (hi.2.trans hj.2.symm)⟩
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg v h)) with u | u
    · exact bad ⟨_,i,hi.1,j,hj.1,u.ne,refined_of_lt E f u e⟩
    · rw [Sym2.eq_swap] at e
      exact bad ⟨_,j,hj.1,i,hi.1,u.ne,refined_of_lt E f u e⟩

theorem adaptive_obstruction (hit : ∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B)
    (ram : CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ r j, Stuck g r j := by
  by_contra! h
  obtain ⟨r,hr⟩ := run g h
  exact finish g hit r hr ram

/-- At a stopping point one old colour defeats all proposed rows, even
after losing up to θ old indices. Labels at both ends must equal the
actual old edge label, not merely one another. -/
theorem robust_clash {r : Vtx → Row} {j : Vtx} (stop : Stuck g r j)
    (y : Vtx) (fresh : ∀ i < j, (r i).v ≠ y)
    (θ : Cardinal.{0}) (small : θ < ℵ_ ω) :
    ∃ n : ℕ, ∀ E : Set Vtx, #E ≤ θ → ∀ b : Vtx → ℕ,
      ∃ x z, x < z ∧ z < j ∧ x ∉ E ∧ z ∉ E ∧ Clash g r y (r z).slot b n x z := by
  classical
  by_contra! avoid
  choose E sz label clean using avoid
  have low : ℵ₀ < (ℵ_ ω : Cardinal.{0}) := by simp
  have hu := mk_iUnion_le_mul E sz
  rw [mk_nat] at hu
  have few : #(⋃ n, E n) < ℵ_ ω := by
    have hh := max_lt low small
    exact hu.trans_lt ((mul_le_mul' (le_max_left ℵ₀ θ) (le_max_right ℵ₀ θ)).trans_lt
      ((mul_eq_self (le_max_left ℵ₀ θ)).trans_lt hh))
  let q (i : Vtx) := (r i).slot
  have miss : ∃ k : Slot, k ∉ q '' (⋃ n, E n) := by
    by_contra! h
    have le := mk_le_mk_of_subset
      (show (univ : Set Slot) ⊆ q '' (⋃ n, E n) from fun i _ => h i)
    rw [mk_univ,mk_ord_toType] at le
    exact few.not_ge (le.trans mk_image_le)
  obtain ⟨k,hk⟩ := miss
  let b (i : Vtx) := label (g s((r i).v,y) - 1) i
  apply stop.2 ⟨y,k,b⟩
  refine ⟨fresh,?_⟩
  intro x z hx hz n h
  change Clash g r y k b n x z at h
  obtain ⟨u,v,a,d,e,p,t⟩ := h
  have outside (i : Vtx) (hi : (r i).slot = k) : i ∉ E n :=
    fun h => hk ⟨i,mem_iUnion.mpr ⟨n,h⟩,hi⟩
  apply clean n x z hx hz (outside x u) (outside z v)
  exact ⟨u.trans v.symm,rfl,a,d,e,by simpa [b,a] using p,by simpa [b,d] using t⟩

/-- Exact negative criterion. A legal prefix includes the old edge
labels, so the extension may depend on them. -/
theorem negative_iff_adaptive :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ c : Sym2 Vtx → ℕ, (∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn c B) ∧
        ∀ r j, ¬ Stuck c r j := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨c,hc⟩ := not_forall.mp hn
    refine ⟨c,fun B hb hz => hc (Or.inl ⟨B,hz,hb⟩),?_⟩
    intro r j stop
    let v (i : Iio j) := (r i.val).v
    have miss : ∃ y, y ∉ range v := by
      by_contra! h
      have he := mk_le_mk_of_subset (show (univ : Set Vtx) ⊆ range v from fun i _ => h i)
      rw [mk_univ,mk_Vtx] at he
      exact (mk_Iio_toType_lt j).not_ge (he.trans mk_range_le)
    obtain ⟨y,hy⟩ := miss
    apply stop.2 ⟨y,(r j).slot,fun _ => 0⟩
    have fresh (i : Vtx) (hi : i < j) : (r i).v ≠ y := fun e => hy ⟨⟨i,hi⟩,e⟩
    refine ⟨fresh,?_⟩
    rintro x z hx hz n ⟨_,_,a,b,d,_,_⟩
    exact hc (Or.inr ⟨n,(r x).v,(r z).v,y,(stop.1 z hz).1 x hx,
      fresh x (hx.trans hz),fresh z hz,d,a,b⟩)
  · rintro ⟨c,hc,extendRow⟩ ram
    obtain ⟨r,j,stop⟩ := adaptive_obstruction c hc ram
    exact extendRow r j stop

end Erdos1168.AdaptiveLinks

#print axioms Erdos1168.AdaptiveLinks.adaptive_obstruction
#print axioms Erdos1168.AdaptiveLinks.robust_clash
#print axioms Erdos1168.AdaptiveLinks.negative_iff_adaptive
