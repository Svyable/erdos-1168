module

public import Erdos1218.LinkRefinement
public import Erdos1218.TrianglePools
public import Erdos1218.DegreeProfile

/-! # A single colourable triangle link in a partition of the past

The pool and the new endpoint can both depend on the entire partition.
Only edges inside one slot are retained. Every full set still has a full
piece in some slot, so this loss is harmless.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Erdos1168.RainbowClique
open Erdos1168.DegreeProfile Erdos1168.TrianglePools

namespace Erdos1168.PoolRefinement

variable (g : Sym2 Vtx → ℕ)

/-- A label need only separate pairs completing a positive monochromatic triangle. -/
def ProperLink (S : Set Vtx) (y : Vtx) (b : Vtx → ℕ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ n : ℕ, x ≠ z → g s(x,y) = n+1 → g s(z,y) = n+1 →
    g s(x,z) = n+1 → b x ≠ b z

def OnePool : Prop :=
  ∀ D : Set Vtx, #D ≤ ℵ_ ω → ∀ q : Vtx → Slot,
    ∃ y ∉ D, ∃ k : Slot, ∃ b : Vtx → ℕ, ProperLink g {x ∈ D | q x = k} y b

private structure Row where
  v : Vtx
  slot : Slot
  label : Vtx → ℕ

private theorem schedule (h : OnePool g) :
    ∃ r : Vtx → Row, Function.Injective (fun i => (r i).v) ∧
      ∀ j, ProperLink g {x | ∃ i < j, (r i).slot = (r j).slot ∧ (r i).v = x}
        (r j).v (r j).label := by
  classical
  obtain ⟨k⟩ := mk_ne_zero_iff.mp ((mk_ord_toType (ℵ_ ω : Cardinal.{0})).trans_ne
    (aleph_pos _).ne')
  let vertex (i : Vtx) (p : ∀ j, j < i → Row) (t : Iio i) := (p t.val t.property).v
  let slots (i : Vtx) (p : ∀ j, j < i → Row) (t : Iio i) := (p t.val t.property).slot
  let part (i : Vtx) (p : ∀ j, j < i → Row) :=
    Function.extend (vertex i p) (slots i p) (fun _ => k)
  have nextRow (i : Vtx) (p : ∀ j, j < i → Row) :
      ∃ u : Row, u.v ∉ range (vertex i p) ∧
        ProperLink g {x ∈ range (vertex i p) | part i p x = u.slot} u.v u.label := by
    have hi : #(Iio i) ≤ ℵ_ ω :=
      Order.lt_succ_iff.mp ((mk_Iio_toType_lt i).trans_le succ_aleph_omega.ge)
    obtain ⟨y,hy,l,b,hb⟩ := h _ (mk_range_le.trans hi) (part i p)
    exact ⟨⟨y,l,b⟩,hy,hb⟩
  let step := fun i p => (nextRow i p).choose
  let r : Vtx → Row := wellFounded_lt.fix step
  have spec (i : Vtx) :
      (r i).v ∉ range (vertex i (fun j _ => r j)) ∧
      ProperLink g {x ∈ range (vertex i (fun j _ => r j)) |
        part i (fun j _ => r j) x = (r i).slot} (r i).v (r i).label := by
    have eq : r i = step i (fun j _ => r j) := WellFounded.fix_eq wellFounded_lt step i
    have hs := (nextRow i (fun j _ => r j)).choose_spec
    unfold step at eq
    rwa [← eq] at hs
  have inj : Function.Injective (fun i => (r i).v) := by
    intro i j e
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((spec j).1 ⟨⟨i,hlt⟩,e⟩).elim
    · exact heq
    · exact ((spec i).1 ⟨⟨j,hgt⟩,e.symm⟩).elim
  refine ⟨r,inj,?_⟩
  intro j
  have loc : Function.Injective (vertex j (fun i _ => r i)) :=
    fun _ _ e => Subtype.ext (inj e)
  have sub : {x | ∃ i < j, (r i).slot = (r j).slot ∧ (r i).v = x} ⊆
      {x ∈ range (vertex j (fun i _ => r i)) |
        part j (fun i _ => r i) x = (r j).slot} := by
    rintro _ ⟨i,hi,he,rfl⟩
    exact ⟨⟨⟨i,hi⟩,rfl⟩,(loc.extend_apply (slots j (fun t _ => r t))
      (fun _ => k) ⟨i,hi⟩).trans he⟩
  exact fun x hx z hz => (spec j).2 x (sub hx) z (sub hz)

theorem negative_of_one_pool (hit : ∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B)
    (h : OnePool g) : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨r,inj,hp⟩ := schedule g h
  let v (i : Vtx) := (r i).v
  let q (i : Vtx) := (r i).slot
  let E (n : ℕ) (p : Sym2 Vtx) := g (Sym2.map v p) = n+1 ∧ (Sym2.map q p).IsDiag
  apply LinkRefinement.negative_of_link_colouring _ E (fun _ j i => (r j).label (v i))
  · intro n j i l hij hlj hil a b d
    exact hp j (v i) ⟨i,hij,Sym2.mk_isDiag_iff.mp a.2,rfl⟩
      (v l) ⟨l,hlj,Sym2.mk_isDiag_iff.mp b.2,rfl⟩ n (inj.ne hil) a.1 b.1 d.1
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
    exact bad ⟨n,i,hi.1,j,hj.1,fun e => hne (congrArg v e),hn,
      Sym2.mk_isDiag_iff.mpr (hi.2.trans hj.2.symm)⟩

private theorem bounded (D : Set Vtx) (hd : #D ≤ ℵ_ ω) : ∃ a : Vtx, D ⊆ Iic a := by
  by_contra! hn
  have cof : IsCofinal D := fun a => by
    obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp (hn a)
    exact ⟨x,hx,(lt_of_not_ge hxa).le⟩
  have h := (Order.cof_le cof).trans hd
  rw [Ordinal.cof_toType, ← succ_aleph_omega, (isRegular_succ (aleph0_le_aleph ω)).cof_ord] at h
  exact (Order.lt_succ _).not_ge h

/-- The old sparse-link test suffices. A small deletion misses a slot. -/
theorem one_pool_of_sparse (hs : SparseLinks g) : OnePool g := by
  intro D hd q
  obtain ⟨a,ha⟩ := bounded D hd
  obtain ⟨y,hy,E,he,hf⟩ := hs a
  have miss : ∃ k : Slot, k ∉ q '' E := by
    by_contra! h
    have le := mk_le_mk_of_subset (show (univ : Set Slot) ⊆ q '' E from fun i _ => h i)
    rw [mk_univ,mk_ord_toType] at le
    exact he.not_ge (le.trans mk_image_le)
  obtain ⟨k,hk⟩ := miss
  refine ⟨y,fun h => hy.not_ge (ha h),k,fun _ => 0,?_⟩
  intro x hx z hz n ne u v w _
  exact hf ⟨x,⟨ha hx.1,fun h => hk ⟨x,h,hx.2⟩⟩,z,⟨ha hz.1,fun h => hk ⟨z,h,hz.2⟩⟩,
    n,ne,(lt_of_le_of_lt (ha hx.1) hy).ne,(lt_of_le_of_lt (ha hz.1) hy).ne,w,u,v⟩

theorem negative_iff_one_pool :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ c : Sym2 Vtx → ℕ, (∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn c B) ∧ OnePool c := by
  constructor
  · intro hn
    obtain ⟨c,hit,hs⟩ := negative_iff_sparse_links.mp hn
    exact ⟨c,hit,one_pool_of_sparse c hs⟩
  · rintro ⟨c,hit,h⟩
    exact negative_of_one_pool c hit h

/-- A strict separation on the input colouring, preserving every positive
edge of any given triangle-free input. Cross-class edges get colour one,
within-class colours are doubled. No small deletion kills all triangles. -/
theorem separate (ht : NoPositiveTriangle g) :
    ∃ c : Sym2 Vtx → ℕ, OnePool c ∧ ¬ SparseLinks c ∧
      ∀ p, c p = 0 → g p = 0 := by
  classical
  have mu : ℵ₀ ≤ (ℵ_ ω : Cardinal.{0}) := aleph0_le_aleph _
  have size : #(ℕ × Slot) ≤ ℵ_ ω := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType]
    exact (mul_le_mul' mu le_rfl).trans (mul_eq_self mu).le
  have gap : (ℵ_ ω : Cardinal.{0}) < #Vtx :=
    (Order.lt_succ _).trans_le (succ_aleph_omega.le.trans mk_Vtx.ge)
  obtain ⟨e⟩ := (Cardinal.le_def (ℕ × Slot) Vtx).mp (size.trans gap.le)
  obtain ⟨k⟩ := mk_ne_zero_iff.mp ((mk_ord_toType (ℵ_ ω : Cardinal.{0})).trans_ne
    (aleph_pos _).ne')
  let decode := Function.extend e id (fun _ => (0,k))
  have dec (i : ℕ × Slot) : decode (e i) = i := e.injective.extend_apply id _ i
  let q (x : Vtx) := (decode x).1
  let c (p : Sym2 Vtx) := if (Sym2.map q p).IsDiag then 2 * g p else 1
  have same (x z : Vtx) (h : q x = q z) : c s(x,z) = 2 * g s(x,z) :=
    ite_eq_left (show (Sym2.map q s(x,z)).IsDiag from Sym2.mk_isDiag_iff.mpr h)
  have diff (x z : Vtx) (h : q x ≠ q z) : c s(x,z) = 1 :=
    ite_eq_right (show ¬ (Sym2.map q s(x,z)).IsDiag from fun he => h (Sym2.mk_isDiag_iff.mp he))
  refine ⟨c,?_,?_,?_⟩
  · intro D hd _
    have out : ∃ y, y ∉ D := by
      by_contra! all
      exact gap.not_ge (mk_univ.ge.trans ((mk_le_mk_of_subset
        (show (univ : Set Vtx) ⊆ D from fun y _ => all y)).trans hd))
    obtain ⟨y,hy⟩ := out
    refine ⟨y,hy,k,q,?_⟩
    intro x hx z hz n ne a b d eq
    rw [same _ _ eq] at d
    have h : q x = q y := by
      by_contra hn
      rw [diff _ _ hn] at a
      omega
    rw [same _ _ h] at a
    rw [same _ _ (eq.symm.trans h)] at b
    exact ht (g s(x,z) - 1) x z y ne (fun r => hy (r ▸ hx.1))
      (fun r => hy (r ▸ hz.1)) (by omega) (by omega) (by omega)
  · intro hs
    obtain ⟨a,ha⟩ := bounded (range e) (mk_range_le.trans size)
    obtain ⟨y,hy,E,he,free⟩ := hs a
    let slot (x : Vtx) := (decode x).2
    have miss : ∃ i : Slot, i ∉ slot '' E := by
      by_contra! all
      have le := mk_le_mk_of_subset (show (univ : Set Slot) ⊆ slot '' E from fun i _ => all i)
      rw [mk_univ,mk_ord_toType] at le
      exact he.not_ge (le.trans mk_image_le)
    obtain ⟨i,hi⟩ := miss
    let t (n : ℕ) := e (n,i)
    have mem (n : ℕ) : t n ∈ Iic a \ E :=
      ⟨ha (mem_range_self _),fun h => hi ⟨t n,h,congrArg Prod.snd (dec (n,i))⟩⟩
    have col (n : ℕ) : q (t n) = n := congrArg Prod.fst (dec (n,i))
    let u := q y + 1
    have neq : q (t u) ≠ q (t (u+1)) := by rw [col,col]; omega
    exact free ⟨t u,mem _,t (u+1),mem _,0,fun h => neq (congrArg q h),
      (lt_of_le_of_lt (mem u).1 hy).ne,(lt_of_le_of_lt (mem (u+1)).1 hy).ne,
      diff _ _ neq,diff _ _ (by rw [col]; unfold u; omega),
      diff _ _ (by rw [col]; unfold u; omega)⟩
  · intro p h
    unfold c at h
    split at h <;> omega

/-- If the positive relation holds, every hitting input has one small
set trapping every outsider. At any scale below aleph omega a single
positive colour works against all deletions and all countable labellings.
The colour may depend on the scale and the outsider. -/
theorem forced_links (hit : ∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B)
    (ram : CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ D : Set Vtx, #D ≤ ℵ_ ω ∧ ∀ y ∉ D, ∀ θ : Cardinal.{0}, θ < ℵ_ ω →
      ∃ n : ℕ, ∀ E : Set Vtx, #E ≤ θ → ∀ b : Vtx → ℕ,
        ∃ x ∈ D \ E, ∃ z ∈ D \ E, x ≠ z ∧ g s(x,y) = n+1 ∧
          g s(z,y) = n+1 ∧ g s(x,z) = n+1 ∧ b x = b z := by
  classical
  have bad : ¬ OnePool g := fun h => negative_of_one_pool g hit h ram
  unfold OnePool at bad
  push Not at bad
  obtain ⟨D,hd,q,fail⟩ := bad
  refine ⟨D,hd,?_⟩
  intro y hy θ hθ
  by_contra! avoid
  choose E small label clean using avoid
  have low : ℵ₀ < (ℵ_ ω : Cardinal.{0}) := by simp
  have hu := mk_iUnion_le_mul E small
  rw [mk_nat] at hu
  have few : #(⋃ n, E n) < ℵ_ ω := by
    have hh := max_lt low hθ
    exact hu.trans_lt ((mul_le_mul' (le_max_left ℵ₀ θ) (le_max_right ℵ₀ θ)).trans_lt
      ((mul_eq_self (le_max_left ℵ₀ θ)).trans_lt hh))
  have miss : ∃ k : Slot, k ∉ q '' (⋃ n, E n) := by
    by_contra! h
    have le := mk_le_mk_of_subset
      (show (univ : Set Slot) ⊆ q '' (⋃ n, E n) from fun i _ => h i)
    rw [mk_univ,mk_ord_toType] at le
    exact few.not_ge (le.trans mk_image_le)
  obtain ⟨k,hk⟩ := miss
  apply fail y hy k (fun x => label (g s(x,y) - 1) x)
  intro x hx z hz n ne a b d
  have mem (w : Vtx) (hw : w ∈ D ∧ q w = k) : w ∈ D \ E n :=
    ⟨hw.1,fun h => hk ⟨w,mem_iUnion.mpr ⟨n,h⟩,hw.2⟩⟩
  simp only [a,b,Nat.add_sub_cancel]
  exact clean n x (mem x hx) z (mem z hz) ne a b d

end Erdos1168.PoolRefinement

#print axioms Erdos1168.PoolRefinement.negative_of_one_pool
#print axioms Erdos1168.PoolRefinement.negative_iff_one_pool
#print axioms Erdos1168.PoolRefinement.separate
#print axioms Erdos1168.PoolRefinement.forced_links
