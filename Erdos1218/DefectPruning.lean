module

public import Erdos1218.CofinalPairLift
public import Erdos1218.ForwardCore

/-!
# Simultaneous deletion of colour-dependent vertex sets

A set is disposable for one colour if it splits into continuum many pieces
of degree at most μ in that colour. The pieces need not form an ordered
peeling. At μ⁺ above the continuum, deleting all incident edges in their
respective colours preserves the existence of a full zero set inside
every restriction. The operation may turn a nonzero pair into a zero pair.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.DefectPruning

open RainbowClique

variable {V : Type} (μ : Cardinal.{0}) (c : Sym2 V → ℕ)

/-- Each label class has degree at most μ in colour n+1. -/
def Disposable (n : ℕ) (D : Set V) : Prop :=
  ∃ f : V → Set ℕ, ∀ x ∈ D, #(star c {y ∈ D | f y = f x} x n) ≤ μ

/-- Any cover by at most continuum many disposable pieces is disposable.
This also handles overlapping pieces and transfinite deletion rounds. -/
theorem disposable_cover {I : Type} (hi : #I ≤ 2 ^ ℵ₀) (n : ℕ)
    (D : Set V) (P : I → Set V) (cover : ∀ x ∈ D, ∃ i, x ∈ P i)
    (small : ∀ i, Disposable μ c n (P i)) : Disposable μ c n D := by
  classical
  by_cases h : Nonempty I
  · choose f hf using small
    have pick (x : V) : ∃ i, x ∈ D → x ∈ P i := by
      by_cases hx : x ∈ D
      · obtain ⟨i, hh⟩ := cover x hx
        exact ⟨i, fun _ => hh⟩
      · exact ⟨h.some, fun he => (hx he).elim⟩
    choose i hh using pick
    obtain ⟨e⟩ := (Cardinal.le_def (I × Set ℕ) (Set ℕ)).mp (by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_set, mk_nat]
      have ht : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor _).le
      exact (mul_le_mul' hi le_rfl).trans (mul_eq_self ht).le)
    refine ⟨fun x => e (i x, f (i x) x), fun x hx =>
      (mk_le_mk_of_subset ?_).trans (hf (i x) x (hh x hx))⟩
    rintro y ⟨⟨hy,he⟩,hne,hcol⟩
    obtain ⟨hi',hf'⟩ := Prod.mk.inj (e.injective he)
    rw [hi'] at hf'
    exact ⟨⟨hi' ▸ hh y hy, hf'⟩, hne, hcol⟩
  · refine ⟨fun _ => ∅, fun x hx => ?_⟩
    exact (h ⟨(cover x hx).choose⟩).elim

/-- Erase an edge if either endpoint was discarded for that colour. -/
noncomputable def trim (D : ℕ → Set V) (e : Sym2 V) : ℕ := by
  classical
  exact if ∀ x ∈ e, x ∉ D (c e - 1) then c e else 0

theorem trim_pos (D : ℕ → Set V) {x y : V} {n : ℕ} :
    trim c D s(x,y) = n+1 ↔ c s(x,y) = n+1 ∧ x ∉ D n ∧ y ∉ D n := by
  classical
  unfold trim
  constructor
  · split
    · rename_i he
      intro hc
      rw [hc, Nat.add_sub_cancel] at he
      exact ⟨hc, he x (by simp), he y (by simp)⟩
    · exact fun h => (Nat.succ_ne_zero n h.symm).elim
  · rintro ⟨hc,hx,hy⟩
    rw [ite_eq_left, hc]
    rw [hc, Nat.add_sub_cancel]
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy

/-- On a full subpiece, every off-diagonal edge survives unchanged.
Neither triangle-freeness nor a partition witness is required. -/
theorem full_agreement (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ)
    (D : ℕ → Set V) (hd : ∀ n, Disposable μ c n (D n))
    (A : Set V) (ha : μ < #A) :
    ∃ B ⊆ A, μ < #B ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → trim c D s(x,y) = c s(x,y) := by
  classical
  have ht : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor _).le
  have hμ := ht.trans hc
  choose f hf using hd
  let g (a : A) (n : ℕ) : Option (Set ℕ) :=
    if a.val ∈ D n then some (f n a.val) else none
  have hr := isRegular_succ hμ
  have hs : #(ℕ → Option (Set ℕ)) ≤ μ := by
    simp only [mk_arrow, mk_option, mk_set, mk_nat, Cardinal.lift_id, add_one_eq ht,
      ← power_mul, mul_eq_self le_rfl]
    exact hc
  obtain ⟨p, hp⟩ := infinite_pigeonhole_card g (Order.succ μ)
    (Order.succ_le_iff.mpr ha) hr.aleph0_le (by
      rw [hr.cof_ord]
      exact hs.trans_lt (Order.lt_succ μ))
  let T : Set V := Subtype.val '' (g ⁻¹' {p})
  have hT : μ < #T := by
    unfold T
    rw [mk_image_eq Subtype.val_injective]
    exact Order.succ_le_iff.mp hp
  have sub : T ⊆ A := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  have same (x : V) (hx : x ∈ T) (n : ℕ) :
      (if x ∈ D n then some (f n x) else none) = p n := by
    obtain ⟨a,h,rfl⟩ := hx
    exact congrFun (show g a = p from h) n
  let lost (e : Sym2 V) := if trim c D e = c e then 0 else c e
  rcases large_star_or_zero lost hμ T hT with ⟨x,hx,n,hn⟩ | ⟨B,hb,hs',hz⟩
  · have edge (y : V) (hy : y ∈ star lost T x n) :
        x ∈ D n ∧ y ∈ D n ∧ f n y = f n x ∧ c s(x,y) = n+1 := by
      have he : lost s(x,y) = n+1 := hy.2.2
      unfold lost at he
      split at he
      · exact (Nat.succ_ne_zero n he.symm).elim
      rename_i hne
      have eq := (same y hy.1 n).trans (same x hx n).symm
      by_cases hxd : x ∈ D n <;> by_cases hyd : y ∈ D n <;> simp [hxd, hyd] at eq
      · exact ⟨hxd, hyd, eq, he⟩
      · exact (hne (((trim_pos c D).mpr ⟨he,hxd,hyd⟩).trans he.symm)).elim
    have hne : (star lost T x n).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Cardinal.mk_eq_zero _] at hn
      exact hn.not_ge zero_le
    obtain ⟨y,hy⟩ := hne
    have inc : star lost T x n ⊆ star c {z ∈ D n | f n z = f n x} x n := by
      intro z hz
      obtain ⟨_,hdz,eq,he⟩ := edge z hz
      exact ⟨⟨hdz,eq⟩,hz.2.1,he⟩
    exact (hn.not_ge ((mk_le_mk_of_subset inc).trans (hf n x (edge y hy).1))).elim
  · refine ⟨B, hb.trans sub, hs', fun x hx y hy hne => ?_⟩
    have he := hz x hx y hy hne
    unfold lost at he
    split at he
    · assumption
    · unfold trim
      split
      · rfl
      · exact he.symm

open FirstDifference

/-- Sharp threshold for preservation of every negative witness by all
simultaneous disposable deletions. At equality μ = continuum it still holds. -/
theorem preserves_iff (hμ : ℵ₀ ≤ μ) :
    (∀ (d : Sym2 (Order.succ μ).ord.ToType → ℕ) (D : ℕ → Set (Order.succ μ).ord.ToType),
      ¬ RamseyAlternative d → (∀ n, Disposable μ d n (D n)) →
      ¬ RamseyAlternative (trim d D)) ↔ (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ := by
  classical
  constructor
  · intro keep
    by_contra! h
    have hr := isRegular_succ hμ
    obtain ⟨_,_,_,_,_,d,_,_,hw⟩ := (distinct_meet_iff hr.aleph0_le).mpr
      (by rw [hr.cof_ord]; exact Order.succ_le_iff.mpr h)
    obtain ⟨e⟩ := (Cardinal.le_def (Order.succ μ).ord.ToType (Set ℕ)).mp
      (by rw [mk_ord_toType, mk_set, mk_nat]; exact Order.succ_le_iff.mpr h)
    apply keep d (fun _ => univ) hw
    · intro n
      refine ⟨e, fun x _ => ?_⟩
      have hempty : star d {y ∈ Set.univ | e y = e x} x n = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hy => hy.2.1 (e.injective hy.1.2).symm
      rw [hempty, Cardinal.mk_eq_zero _]
      exact zero_le
    · refine Or.inl ⟨univ, fun x _ y _ _ => ?_, by rw [mk_univ, mk_ord_toType]⟩
      unfold trim
      exact ite_eq_right (fun he => he x (by simp) (mem_univ _))
  · intro hc d D hw hd
    rintro (⟨A,hz,ha⟩ | ⟨n,x,y,z,p,q,r,a,b,e⟩)
    · obtain ⟨B,hb,hbig,hs⟩ := full_agreement μ d hc D hd A
        (by rw [ha]; exact Order.lt_succ _)
      exact hw (Or.inl ⟨B, fun x hx y hy hne =>
        (hs x hx y hy hne).symm.trans (hz x (hb hx) y (hb hy) hne),
        le_antisymm ((mk_set_le B).trans (mk_ord_toType _).le) (Order.succ_le_iff.mpr hbig)⟩)
    · exact hw (Or.inr ⟨n,x,y,z,p,q,r,((trim_pos d D).mp a).1,
        ((trim_pos d D).mp b).1,((trim_pos d D).mp e).1⟩)

/-- A low-degree deletion round is disposable, even if the test for low
degree only counts neighbours inside that round. -/
theorem disposable_rounds {I : Type} (hi : #I ≤ 2 ^ ℵ₀) (n : ℕ)
    (A : Set V) (P : I → Set V)
    (hs : ∀ i, ∀ x ∈ P i, #(star c (P i) x n) ≤ μ) :
    Disposable μ c n (A ∩ ⋃ i, P i) := by
  refine disposable_cover μ c hi n _ P (fun _ hx => mem_iUnion.mp hx.2) ?_
  intro i
  refine ⟨fun _ => ∅, fun x hx => (mk_le_mk_of_subset ?_).trans (hs i x hx)⟩
  exact fun y hy => ⟨hy.1.1, hy.2⟩

private theorem disposable_union (n : ℕ) {A B : Set V}
    (ha : Disposable μ c n A) (hb : Disposable μ c n B) :
    Disposable μ c n (A ∪ B) := by
  let P (i : ℕ) := if i = 0 then A else B
  refine disposable_cover μ c (I := ℕ) (by rw [mk_nat]; exact (Cardinal.cantor _).le)
    n _ P ?_ ?_
  · rintro x (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  · intro i
    unfold P
    split <;> assumption

open Erdos1168.ForwardCore

/-- After arbitrary disposable deletions for each colour, almost every
vertex has arbitrarily late full forward stars in colours whose surviving
graphs resist all continuum labellings with defect at most μ. -/
theorem robust_centres [LinearOrder V] (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (hit : ∀ B : Set V, μ < #B → ¬ ZeroOn c B)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (A : Set V) (S : ℕ → Set V) (hd : ∀ n, Disposable μ c n (A \ S n)) :
    ∃ E ⊆ A, #E ≤ μ ∧ ∀ x ∈ A \ E, ∀ m : ℕ, ∃ n ≥ m,
      x ∈ S n ∧ μ < #(ForwardFiber c (A ∩ S n) x n) ∧
        ¬ Disposable μ c n (A ∩ S n) := by
  classical
  have hμ := (Cardinal.cantor ℵ₀).le.trans hc
  let D (n : ℕ) := if Disposable μ c n (A ∩ S n) then A else A \ S n
  have hD (n : ℕ) : Disposable μ c n (D n) := by
    unfold D
    split
    · rename_i h
      have h' := disposable_union μ c n (hd n) h
      rwa [Set.sdiff_union_inter] at h'
    · exact hd n
  let d := trim c D
  have hdHit (B : Set V) (hb : μ < #B) (hz : ZeroOn d B) : False := by
    obtain ⟨T,ht,ht',he⟩ := full_agreement μ c hc D hD B hb
    exact hit T ht' fun x hx y hy hne =>
      (he x hx y hy hne).symm.trans (hz x (ht hx) y (ht hy) hne)
  have hsmall := forward_core_small_complement μ hμ hinit d
    (fun n x y z p q r a b e => htri n x y z p q r ((trim_pos c D).mp a).1
      ((trim_pos c D).mp b).1 ((trim_pos c D).mp e).1) hdHit A
  refine ⟨A \ ForwardCore μ d A, fun _ h => h.1, hsmall, ?_⟩
  intro x hx m
  have hcore : x ∈ ForwardCore μ d A := by
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
  obtain ⟨n,hn,hbig⟩ := hcore.2 m
  have alive {a : V} (ha : a ∈ A) (hne : a ∉ D n) :
      a ∈ S n ∧ ¬ Disposable μ c n (A ∩ S n) := by
    unfold D at hne
    split at hne
    · exact (hne ha).elim
    · exact ⟨Classical.byContradiction fun h => hne ⟨ha,h⟩, by assumption⟩
  have hex : (ForwardFiber d A x n).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Cardinal.mk_eq_zero _] at hbig
    exact hbig.not_ge zero_le
  obtain ⟨y, hy⟩ := hex
  obtain ⟨hx',hn'⟩ := alive hx.1 ((trim_pos c D).mp hy.2.2).2.1
  refine ⟨n,hn,hx',hbig.trans_le (mk_le_mk_of_subset ?_),hn'⟩
  intro z hz
  obtain ⟨he,_,hnz⟩ := (trim_pos c D).mp hz.2.2
  exact ⟨⟨hz.1, (alive hz.1 hnz).1⟩, hz.2.1, he⟩

open Ordinal Erdos1218.EHR

/-- After the specified rounds, also remove all vertices with small
remaining degree. The chromatic obstruction will live on the centres. -/
def centres (A : Set V) (P : ℕ → Set V) (n : ℕ) : Set V :=
  {x ∈ A \ P n | μ < #(star c (A \ P n) x n)}

/-- Stronger than one chromatic star per full set. The exceptional set
is uniform in the requested lower bound m. Each P n may be a union
of continuum many simultaneous or successive low-degree rounds. -/
theorem robust_centres_1168 (d : Sym2 Vtx → ℕ) (hw : ¬ RamseyAlternative d)
    (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω) (A : Set Vtx)
    (P : ℕ → Set Vtx) (hp : ∀ n, Disposable (ℵ_ ω) d n (A ∩ P n)) :
    let S := centres (ℵ_ ω) d A P
    ∃ E ⊆ A, #E ≤ ℵ_ ω ∧ ∀ x ∈ A \ E, ∀ m : ℕ, ∃ n ≥ m,
      x ∈ S n ∧ ℵ_ ω < #(ForwardFiber d (S n) x n) ∧
      ∀ f : Vtx → Set ℕ, ∃ y ∈ S n,
        ℵ_ ω < #(star d {z ∈ S n | f z = f y} y n) := by
  classical
  intro S
  have hinit (x : Vtx) : #(Iic x) ≤ ℵ_ ω := by
    have h := mk_Iic_lt x (by rw [mk_Vtx, type_toType])
      (by rw [mk_Vtx]; exact aleph0_le_aleph _)
    exact Order.lt_succ_iff.mp (h.trans_le (mk_Vtx.le.trans succ_aleph_omega.ge))
  have hit (B : Set Vtx) (hb : ℵ_ ω < #B) (hz : ZeroOn d B) : False :=
    hw (Or.inl ⟨B,hz,le_antisymm ((mk_set_le B).trans mk_Vtx.le)
      (succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr hb))⟩)
  have hd (n : ℕ) : Disposable (ℵ_ ω) d n (A \ S n) := by
    let L := (A \ P n) \ S n
    have low : Disposable (ℵ_ ω) d n L := by
      refine ⟨fun _ => ∅, fun x hx => ?_⟩
      have hs : #(star d (A \ P n) x n) ≤ ℵ_ ω :=
        le_of_not_gt fun h => hx.2 ⟨hx.1,h⟩
      exact (mk_le_mk_of_subset (show star d {y ∈ L | (∅ : Set ℕ) = ∅} x n ⊆
        star d (A \ P n) x n from fun _ h => ⟨h.1.1.1,h.2⟩)).trans hs
    have he : A \ S n = (A ∩ P n) ∪ L := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ P n
        · exact Or.inl ⟨hx.1,h⟩
        · exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, fun h => h.1.2 hx.2⟩
        · exact ⟨hx.1.1,hx.2⟩
    rw [he]
    exact disposable_union _ d n (hp n) low
  obtain ⟨E,hE,hs,hx⟩ := robust_centres _ d hc hinit hit
    (fun n x y z p q r a b e => hw (Or.inr ⟨n,x,y,z,p,q,r,a,b,e⟩)) A S hd
  refine ⟨E,hE,hs,fun x h m => ?_⟩
  obtain ⟨n,hn,ha,hb,hr⟩ := hx x h m
  have he : A ∩ S n = S n := inter_eq_self_of_subset_right (fun _ h => h.1.1)
  rw [he] at hb hr
  refine ⟨n,hn,ha,hb,fun f => ?_⟩
  by_contra! he'
  exact hr ⟨f,he'⟩

end Erdos1168.DefectPruning

#print axioms Erdos1168.DefectPruning.disposable_cover
#print axioms Erdos1168.DefectPruning.full_agreement
#print axioms Erdos1168.DefectPruning.preserves_iff
#print axioms Erdos1168.DefectPruning.disposable_rounds
#print axioms Erdos1168.DefectPruning.robust_centres
#print axioms Erdos1168.DefectPruning.robust_centres_1168
