module

public import Erdos1218.DefectPruning
public import Erdos1218.LargeFiberReduction

/-!
# Persistent two-sided centres at a prescribed endpoint

Inside a full set, one small pool suffices for every outside endpoint
and every finite history. Each move uses the same colour for the
incoming edges from the pool and the outgoing edges into the current
region. Only the incoming star is used to define the next region.
-/

@[expose] public section

open Set Cardinal Ordinal Erdos1218.EHR
open Erdos1168.RainbowClique Erdos1168.ForwardCore
open Erdos1168.FirstDifference Erdos1168.DefectPruning

namespace Erdos1168.PersistentCentres

variable (c : Sym2 Vtx → ℕ)

/-- A legal earlier centre must leave a full child containing y. -/
def Moves (R D : Set Vtx) (y : Vtx) (n : ℕ) : Set Vtx :=
  {x | x ∈ D ∧ x ∈ R ∧ y ∈ ForwardFiber c R x n ∧ (ℵ_ ω) < #(ForwardFiber c R x n)}

private theorem initial (x : Vtx) : #(Iic x) ≤ (ℵ_ ω) := by
  have h := mk_Iic_lt x (by rw [mk_Vtx, type_toType])
    (by rw [mk_Vtx]; exact aleph0_le_aleph _)
  exact Order.lt_succ_iff.mp (h.trans_le (mk_Vtx.le.trans succ_aleph_omega.ge))

private theorem discard (R : Set Vtx) (n : ℕ) :
    Disposable (ℵ_ ω) c n {x ∈ R | #(ForwardFiber c R x n) ≤ (ℵ_ ω)} := by
  refine ⟨fun _ => ∅, fun x hx => ?_⟩
  have h : star c {y ∈ R | #(ForwardFiber c R y n) ≤ (ℵ_ ω)} x n ⊆
      Iic x ∪ ForwardFiber c R x n := by
    intro y hy
    rcases le_or_gt y x with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hy.1.1,h,hy.2.2⟩
  refine (mk_le_mk_of_subset ?_).trans ((mk_le_mk_of_subset h).trans
    ((mk_union_le _ _).trans ((add_le_add (initial x) hx.2).trans
      (add_eq_self (aleph0_le_aleph ω)).le)))
  exact fun _ hy => ⟨hy.1.1,hy.2⟩

/-- The same colour supports both sides at y. In particular a large
backward fibre cannot always be assigned to a forward-sparse colour. -/
theorem two_sided (ht : NoPositiveTriangle c) (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω)
    (R : Set Vtx) :
    ∃ M ⊆ R, #M ≤ (ℵ_ ω) ∧
      ∀ _ : (∀ T ⊆ R, ℵ_ ω < #T → ¬ ZeroOn c T),
      ∀ y ∈ R, y ∉ M → ∀ m : ℕ, ∀ θ : Cardinal.{0}, θ < (ℵ_ ω) →
      ∃ n ≥ m, ¬ Disposable (ℵ_ ω) c n R ∧ (ℵ_ ω) < #(ForwardFiber c R y n) ∧
        θ < #(Moves c R M y n) := by
  classical
  by_cases strong : ∀ T ⊆ R, ℵ_ ω < #T → ¬ ZeroOn c T
  case neg => exact ⟨∅, empty_subset _, by simp, fun h => (strong h).elim⟩
  let D (n : ℕ) := if Disposable (ℵ_ ω) c n R then R else
    {x ∈ R | #(ForwardFiber c R x n) ≤ (ℵ_ ω)}
  have hd (n : ℕ) : Disposable (ℵ_ ω) c n (D n) := by
    unfold D
    split
    · assumption
    · exact discard c R n
  let d := trim c D
  have hit (B : Set Vtx) (hbr : B ⊆ R) (hb : (ℵ_ ω) < #B) (hz : ZeroOn d B) : False := by
    obtain ⟨T,ht,hbig,he⟩ := full_agreement _ c hc D hd B hb
    exact strong T (ht.trans hbr) hbig fun x hx y hy hne =>
      (he x hx y hy hne).symm.trans (hz x (ht hx) y (ht hy) hne)
  have tri : NoPositiveTriangle d := fun n x y z p q r a b e =>
    ht n x y z p q r ((trim_pos c D).mp a).1 ((trim_pos c D).mp b).1
      ((trim_pos c D).mp e).1
  obtain ⟨P,hp,hsize,fan⟩ := fans_with_large_fibers d (μ := (ℵ_ ω)) (by simp) R hit tri
  let M := R ∩ ⋃ x : P, Iic x.val
  have hM : #M ≤ (ℵ_ ω) := (mk_le_mk_of_subset inter_subset_right).trans
    ((mk_iUnion_le_mul (fun x : P => Iic x.val) (fun x => initial x.val)).trans
      ((mul_le_mul' hsize le_rfl).trans (mul_eq_self (aleph0_le_aleph ω)).le))
  have sub : P ⊆ M := fun x hx => ⟨hp hx,mem_iUnion.mpr ⟨⟨x,hx⟩,mem_Iic.mpr (le_refl x)⟩⟩
  refine ⟨M,inter_subset_left,hM,fun _ => ?_⟩
  intro y hy hout m θ hθ
  obtain ⟨x,k,hx,hk,_⟩ := fan y hy (fun h => hout (sub h)) θ hθ
  have high : ∃ i, m ≤ k i := by
    by_contra! h
    let f (i : ℕ) : Fin m := ⟨k i,h i⟩
    have hf : Function.Injective f := fun _ _ e => k.injective (congrArg Fin.val e)
    have hh := mk_le_of_injective hf
    rw [mk_nat,mk_fin] at hh
    exact natCast_lt_aleph0.not_ge hh
  obtain ⟨i,hi⟩ := high
  have live {a : Vtx} (ha : a ∈ R) (hn : a ∉ D (k i)) :
      ¬ Disposable (ℵ_ ω) c (k i) R ∧ (ℵ_ ω) < #(ForwardFiber c R a (k i)) := by
    unfold D at hn
    split at hn
    · exact (hn ha).elim
    · exact ⟨by assumption, lt_of_not_ge fun h => hn ⟨ha,h⟩⟩
  obtain ⟨hr,hy'⟩ := live hy ((trim_pos c D).mp (hk i).1).2.2
  refine ⟨k i,hi,hr,hy',(hk i).2.trans_le (mk_le_mk_of_subset ?_)⟩
  intro z hz
  obtain ⟨he,hz',_⟩ := (trim_pos c D).mp hz.2
  have hzy : z < y := lt_of_not_ge fun h =>
    hout ⟨hy,mem_iUnion.mpr ⟨⟨z,hz.1⟩,h⟩⟩
  exact ⟨sub hz.1,hp hz.1,⟨hy,hzy,he⟩,(live (hp hz.1) hz').2⟩

/-- A closed family of regions for one pool. The endpoint, the lower
colour cutoff and the requested multiplicity are chosen after the family.
Every offered centre leads to another region containing the endpoint. -/
def Persistent (A D : Set Vtx) (F : Set (Set Vtx)) : Prop :=
  A ∈ F ∧ ∀ R ∈ F, R ⊆ A ∧ ∀ y ∈ R, y ∉ D → ∀ m : ℕ, ∀ θ : Cardinal.{0}, θ < ℵ_ ω →
    ∃ n ≥ m, ¬ Disposable (ℵ_ ω) c n R ∧ ℵ_ ω < #(ForwardFiber c R y n) ∧
      θ < #({x ∈ Moves c R D y n | ForwardFiber c R x n ∈ F} : Set Vtx)

/-- The entire finite-history tree fits in at most aleph omega regions.
The fixed endpoint survives each move without a fusion assumption. -/
theorem persistent_centres (ht : NoPositiveTriangle c) (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω)
    (A : Set Vtx) (hit : ∀ T ⊆ A, ℵ_ ω < #T → ¬ ZeroOn c T) :
    ∃ D ⊆ A, #D ≤ ℵ_ ω ∧ ∃ F : Set (Set Vtx), #F ≤ ℵ_ ω ∧ Persistent c A D F := by
  classical
  have hμ := aleph0_le_aleph (ω : Ordinal.{0})
  choose M sub small step using two_sided c ht hc
  have emb (R : Set Vtx) : Nonempty (M R ↪ Slot) :=
    (Cardinal.le_def _ _).mp (by simpa only [mk_ord_toType] using small R)
  obtain ⟨v⟩ := mk_ne_zero_iff.mp (mk_Vtx.trans_ne (aleph_pos _).ne')
  let pick (R : Set Vtx) (i : Slot) :=
    if h : ∃ x : M R, (emb R).some x = i then h.choose.val else v
  have idx (R : Set Vtx) (x : M R) : pick R ((emb R).some x) = x.val := by
    have h : ∃ z : M R, (emb R).some z = (emb R).some x := ⟨x,rfl⟩
    simp only [pick, dite_eq_left h]
    exact congrArg Subtype.val ((emb R).some.injective h.choose_spec)
  let T : List (Slot × ℕ) → Set Vtx := List.rec A
    (fun k _ R => ForwardFiber c R (pick R k.1) k.2)
  have subT (t : List (Slot × ℕ)) : T t ⊆ A := by
    induction t with
    | nil => exact Subset.rfl
    | cons k t ih => exact fun _ h => ih h.1
  have ht : #(List (Slot × ℕ)) ≤ ℵ_ ω := by
    apply (mk_list_le_max _).trans
    apply max_le hμ
    simp only [mk_prod,mk_nat,mk_ord_toType,Cardinal.lift_id]
    exact (mul_le_mul' le_rfl hμ).trans (mul_eq_self hμ).le
  let D := ⋃ t, M (T t)
  refine ⟨D,iUnion_subset fun t => (sub _).trans (subT t),
    (mk_iUnion_le_mul _ (fun t => small (T t))).trans
      ((mul_le_mul' ht le_rfl).trans (mul_eq_self hμ).le),
    range T,mk_range_le.trans ht,⟨[],rfl⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  refine ⟨subT t,?_⟩
  intro y hy hn m θ hθ
  have inc : M (T t) ⊆ D := subset_iUnion (fun t => M (T t)) t
  obtain ⟨n,hmin,hnd,hy',hbig⟩ := step (T t) (fun B hb => hit B (hb.trans (subT t))) y hy (fun h => hn (inc h)) m θ hθ
  refine ⟨n,hmin,hnd,hy',hbig.trans_le (mk_le_mk_of_subset ?_)⟩
  intro x hx
  let a : M (T t) := ⟨x,hx.1⟩
  refine ⟨⟨inc hx.1,hx.2⟩,⟨((emb (T t)).some a,n) :: t,?_⟩⟩
  change ForwardFiber c (T t) (pick (T t) ((emb (T t)).some a)) n = _
  rw [idx]

/-- No well-founded ranking of the full regions can force descent even
after choosing the cutoff and the exceptional degree at the current node.
The ranking may be chosen after seeing the pool and the endpoint. -/
theorem rank_escape {W : Type*} [LinearOrder W] [WellFoundedLT W]
    {A D : Set Vtx} {F : Set (Set Vtx)} (h : Persistent c A D F)
    {y : Vtx} (hy : y ∈ A) (hout : y ∉ D) (rank : Set Vtx → W) :
    ∃ R ∈ F, y ∈ R ∧ R ⊆ A ∧ ℵ_ ω < #R ∧
      ∀ m : ℕ, ∀ θ : Cardinal.{0}, θ < ℵ_ ω → ∃ n ≥ m,
        ¬ Disposable (ℵ_ ω) c n R ∧ ℵ_ ω < #(ForwardFiber c R y n) ∧
        θ < #({x ∈ Moves c R D y n | rank R ≤ rank (ForwardFiber c R x n)} : Set Vtx) := by
  let U := {R ∈ F | y ∈ R}
  obtain ⟨_,⟨R,hr,rfl⟩,hmin⟩ := wellFounded_lt.has_min (rank '' U)
    ⟨rank A,A,⟨h.1,hy⟩,rfl⟩
  obtain ⟨sub,step⟩ := h.2 R hr.1
  have hstep := step y hr.2 hout
  obtain ⟨n,_,_,hbig,_⟩ := hstep 0 0 (aleph_pos _)
  have sub' : ForwardFiber c R y n ⊆ R := fun _ ha => ha.1
  refine ⟨R,hr.1,hr.2,sub,hbig.trans_le (mk_le_mk_of_subset sub'),?_⟩
  intro m θ hθ
  obtain ⟨k,hk,hd,hf,hm⟩ := hstep m θ hθ
  refine ⟨k,hk,hd,hf,hm.trans_le (mk_le_mk_of_subset ?_)⟩
  intro x hx
  exact ⟨hx.1, le_of_not_gt (hmin _ ⟨_,⟨hx.2,hx.1.2.2.1⟩,rfl⟩)⟩

/-- The two large successor regions are disjoint. Following the earlier
centre keeps y, whereas following y loses it. -/
theorem fork_disjoint (tri : NoPositiveTriangle c) {R D : Set Vtx}
    {x y : Vtx} {n : ℕ} (hx : x ∈ Moves c R D y n) :
    Disjoint (ForwardFiber c R x n) (ForwardFiber c R y n) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  have hxy := hx.2.2.1
  exact tri n x y z hxy.2.1.ne hz.2.1.ne hy.2.1.ne hxy.2.2 hz.2.2 hy.2.2

/-- The original negative partition relation is equivalent in the
small-continuum case to a persistent family on every full restriction. -/
theorem negative_iff_persistent (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω+1) : Cardinal.{0}) ↔
    ∃ d : Sym2 Vtx → ℕ, NoPositiveTriangle d ∧
      ∀ A : Set Vtx, #A = ℵ_ (ω+1) →
        ∃ D ⊆ A, #D ≤ ℵ_ ω ∧ ∃ F : Set (Set Vtx), #F ≤ ℵ_ ω ∧ Persistent d A D F := by
  classical
  constructor
  · intro hn
    rw [cardinalCountableColorRamsey_iff] at hn
    obtain ⟨d,hd⟩ := not_forall.mp hn
    have ht : NoPositiveTriangle d := fun n x y z p q r a b e =>
      hd (Or.inr ⟨n,x,y,z,p,q,r,a,b,e⟩)
    refine ⟨d,ht,fun A _ => persistent_centres d ht hc A ?_⟩
    exact fun T _ hbig hz => hd (Or.inl ⟨T,hz,le_antisymm ((mk_set_le T).trans mk_Vtx.le)
      (succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr hbig))⟩)
  · rintro ⟨d,tri,per⟩ ram
    rcases ram d with ⟨A,hz,ha⟩ | ⟨n,x,y,z,p,q,r,a,b,e⟩
    · obtain ⟨D,_,hs,F,_,h⟩ := per A ha
      have hex : ∃ y ∈ A, y ∉ D := by
        by_contra! hsub
        have hle := (mk_le_mk_of_subset hsub).trans hs
        rw [ha, ← succ_aleph_omega] at hle
        exact (Order.lt_succ _).not_ge hle
      obtain ⟨y,hy,hout⟩ := hex
      obtain ⟨n,_,_,hbig,_⟩ := (h.2 A h.1).2 y hy hout 0 0 (aleph_pos _)
      obtain ⟨⟨z,hz'⟩⟩ := mk_ne_zero_iff.mp (lt_of_le_of_lt zero_le hbig).ne'
      exact Nat.succ_ne_zero n (hz'.2.2.symm.trans (hz y hy z hz'.1 hz'.2.1.ne))
    · exact tri n x y z p q r a b e

/-- A concrete obstruction. If a full restriction permits a descending
rank after *every* proposed pool, then the colouring admits a full zero
set. One adverse endpoint per pool suffices. -/
theorem zero_of_descent {W : Type*} [LinearOrder W] [WellFoundedLT W]
    (tri : NoPositiveTriangle c) (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω)
    (A : Set Vtx)
    (desc : ∀ D ⊆ A, #D ≤ ℵ_ ω → ∃ y ∈ A, y ∉ D ∧ ∃ rank : Set Vtx → W,
      ∀ R ⊆ A, y ∈ R → ℵ_ ω < #R →
        ∃ m : ℕ, ∃ θ : Cardinal.{0}, θ < ℵ_ ω ∧ ∀ n ≥ m,
          ¬ Disposable (ℵ_ ω) c n R → ℵ_ ω < #(ForwardFiber c R y n) →
          #({x ∈ Moves c R D y n | rank R ≤ rank (ForwardFiber c R x n)} : Set Vtx) ≤ θ) :
    ∃ B ⊆ A, ZeroOn c B ∧ #B = ℵ_ (ω+1) := by
  classical
  by_contra hn
  have hit (B : Set Vtx) (hb : B ⊆ A) (hs : ℵ_ ω < #B) (hz : ZeroOn c B) : False :=
    hn ⟨B,hb,hz,le_antisymm ((mk_set_le B).trans mk_Vtx.le)
      (succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr hs))⟩
  obtain ⟨D,hd,hs,F,_,h⟩ := persistent_centres c tri hc A hit
  obtain ⟨y,hy,hout,r,hr⟩ := desc D hd hs
  obtain ⟨R,_,hy',sub,hbig,escape⟩ := rank_escape c h hy hout r
  obtain ⟨m,θ,hθ,bound⟩ := hr R sub hy' hbig
  obtain ⟨n,hn',hard,hf,hm⟩ := escape m θ hθ
  exact hm.not_ge (bound n hn' hard hf)

end Erdos1168.PersistentCentres

#print axioms Erdos1168.PersistentCentres.two_sided
#print axioms Erdos1168.PersistentCentres.persistent_centres
#print axioms Erdos1168.PersistentCentres.rank_escape
#print axioms Erdos1168.PersistentCentres.fork_disjoint
#print axioms Erdos1168.PersistentCentres.negative_iff_persistent
#print axioms Erdos1168.PersistentCentres.zero_of_descent
