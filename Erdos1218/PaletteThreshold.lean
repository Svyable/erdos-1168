module

public import Erdos1218.CommonFiberSchedule
public import Erdos1218.CoordinateCollision
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Exact continuum threshold for sharing infinitely many colors

Assign a separate positive color to each split of the countable binary tree.
Any two branches have finitely many common prefixes. Consequently even two
distinct vertices cannot share infinitely many incident colors. For successor
cardinals above the continuum, the common-schedule theorem gives the converse.
-/

@[expose] public section

open Cardinal Set Erdos1168.CoordinateCollision

namespace Erdos1168.RainbowClique

/-- Positive color indices incident to a vertex. Index n denotes color n+1. -/
def incidentColors {V : Type} (c : Sym2 V → ℕ) (y : V) : Set ℕ :=
  {n | ∃ x : V, c s(x,y) = n+1}

private noncomputable def prefix (a : Set ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter (· ∈ a)

private noncomputable def label : (ℕ × Finset ℕ) ↪ ℕ :=
  ((Cardinal.le_def _ _).mp (by
    simp only [mk_prod, mk_finset_of_infinite, mk_nat, Cardinal.lift_id, mul_eq_self le_rfl, le_refl])).some

private noncomputable def node (a : Set ℕ) (i : ℕ) : ℕ :=
  label (i, prefix a i)

private theorem same_node {a b : Set ℕ} {i j : ℕ} (h : node a i = node b j) :
    i = j ∧ prefix a i = prefix b j := by
  have he : (i, prefix a i) = (j, prefix b j) := label.injective h
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

private def splits (a b : Set ℕ) (n : ℕ) : Prop :=
  ∃ i : ℕ, node a i = n ∧ node b i = n ∧ ¬ (i ∈ a ↔ i ∈ b)

private def splitEdges {V : Type} (v : V → Set ℕ) (n : ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => splits (v x) (v y) n, fun x y => by
    apply propext
    constructor <;> rintro ⟨i,ha,hb,h⟩ <;> exact ⟨i,hb,ha,fun hi => h hi.symm⟩⟩

private theorem mismatch {a b : Set ℕ} (hne : a ≠ b) : ∃ i : ℕ, ¬ (i ∈ a ↔ i ∈ b) := by
  classical
  by_contra! h
  exact hne (Set.ext h)

private theorem exists_split {a b : Set ℕ} (hne : a ≠ b) : ∃ n, splits a b n := by
  classical
  let h := mismatch hne
  let i := Nat.find h
  have hp : prefix a i = prefix b i := by
    ext j
    by_cases hj : j < i
    · have he : j ∈ a ↔ j ∈ b := by
        by_contra hm
        exact (Nat.not_le_of_lt hj) (Nat.find_min' h hm)
      simp [prefix,hj,he]
    · simp [prefix,hj]
  refine ⟨node a i,i,rfl,?_,Nat.find_spec h⟩
  simp only [node,hp]

private theorem split_triangle {a b d : Set ℕ} {n : ℕ}
    (hab : splits a b n) (had : splits a d n) (hbd : splits b d n) : False := by
  obtain ⟨i,ha,hb,hab⟩ := hab
  obtain ⟨j,ha',_,had⟩ := had
  obtain ⟨k,hb',_,hbd⟩ := hbd
  have hj := (same_node (ha.trans ha'.symm)).1
  have hk := (same_node (hb.trans hb'.symm)).1
  subst j
  subst k
  tauto

/-- At every cardinal at most continuum, a positive complete coloring can
have triangle-free colors and pairwise finite intersections of vertex palettes. -/
theorem exists_coloring_finite_common_colors {V : Type}
    (hV : #V ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ∃ c : Sym2 V → ℕ, NoPositiveTriangle c ∧
      (∀ x y : V, x ≠ y → 0 < c s(x,y)) ∧
      ∀ x y : V, x ≠ y → (incidentColors c x ∩ incidentColors c y).Finite := by
  classical
  obtain ⟨v⟩ := (Cardinal.le_def V (Set ℕ)).mp (by simpa only [mk_set,mk_nat] using hV)
  let e := splitEdges v
  let c := colour e
  have edge {x y : V} {n : ℕ} (h : c s(x,y) = n+1) : splits (v x) (v y) n :=
    adj_of_colour e h
  refine ⟨c,fun _ _ _ _ _ _ _ h1 h2 h3 => split_triangle (edge h1) (edge h2) (edge h3),?_,?_⟩
  · intro x y hxy
    obtain ⟨n,hn⟩ := exists_split (v.injective.ne hxy)
    exact colour_pos e (n := n) (e := s(x,y)) hn
  · intro x y hxy
    obtain ⟨d,hd⟩ := mismatch (v.injective.ne hxy)
    apply ((Set.finite_Iic d).image (node (v x))).subset
    rintro n ⟨⟨u,hu⟩,⟨w,hw⟩⟩
    obtain ⟨i,_,hi,_⟩ := edge hu
    obtain ⟨j,_,hj,_⟩ := edge hw
    obtain ⟨he,hp⟩ := same_node (hi.trans hj.symm)
    subst j
    refine ⟨i,?_,hi⟩
    by_contra! h
    have eqv := Finset.ext_iff.mp hp d
    exact hd (by simpa [prefix,show d < i from h] using eqv)

/-- The continuum bound is necessary even for the weakest consequence
of synchronization: two endpoints with infinitely many common colors. -/
theorem continuum_le_iff_two_shared_palettes {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) :
    (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ ↔
      ∀ c : Sym2 (Order.succ μ).ord.ToType → ℕ, NoPositiveTriangle c →
        (∀ S : Set (Order.succ μ).ord.ToType, μ < #S → ¬ ZeroOn c S) →
        ∃ x y, x ≠ y ∧ (incidentColors c x ∩ incidentColors c y).Infinite := by
  classical
  constructor
  · intro hc c ht hit
    have hm := (Cardinal.cantor ℵ₀).trans_le hc
    have hU : μ < #(Set.univ : Set (Order.succ μ).ord.ToType) := by
      rw [mk_univ,mk_ord_toType]
      exact Order.lt_succ _
    obtain ⟨D,_,_,B,_,hb,f,hf,hfib⟩ := common_large_fiber_schedule c hc
      (fun _ => 0) (fun _ => zero_le.trans_lt hm) _ hU (fun S _ => hit S) ht
    have hns : ¬ B.Subsingleton := fun hs =>
      hb.not_ge (hs.cardinalMk_le_one.trans (one_le_aleph0.trans hμ))
    obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hns
    have seen (z) (hz : z ∈ B) (i : ℕ) : f i ∈ incidentColors c z := by
      obtain ⟨w⟩ := mk_ne_zero_iff.mp (hfib z hz i).ne'
      exact ⟨w.1,w.2.2⟩
    refine ⟨x,y,hxy,(Set.infinite_range_of_injective hf.injective).mono ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨seen x hx i,seen y hy i⟩
  · intro hall
    by_contra! h
    have hsize : #((Order.succ μ).ord.ToType) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
      rw [mk_ord_toType]
      exact Order.succ_le_of_lt h
    obtain ⟨c,ht,hpos,hfin⟩ := exists_coloring_finite_common_colors hsize
    have hit (S : Set (Order.succ μ).ord.ToType) (hs : μ < #S) : ¬ ZeroOn c S := by
      intro hz
      have sub : S.Subsingleton := fun x hx y hy => by
        by_contra hne
        exact (Nat.ne_of_gt (hpos x y hne)) (hz x hx y hy hne)
      exact hs.not_ge (sub.cardinalMk_le_one.trans (one_le_aleph0.trans hμ))
    obtain ⟨x,y,hxy,hinf⟩ := hall c ht hit
    exact hinf (hfin x y hxy)

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.exists_coloring_finite_common_colors
#print axioms Erdos1168.RainbowClique.continuum_le_iff_two_shared_palettes
