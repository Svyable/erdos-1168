module

public import Erdos1218.RainbowClique
public import Erdos1218.CoordinateCollision

/-! # Large rectangle cores of negative colorings
Separate the small-catalogue ideal argument from the cardinal
construction of the catalogue. Pruning to complete monochromatic
rectangles preserves the witness whenever these occur hereditarily.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RectangleCore

universe u

variable {V : Type}

/-- A small catalogue of left-hand sets covers each endpoint by a
monochromatic rectangle. Pos may be positivity for any suitable
complete ideal; the abstract union axiom is all the proof needs. -/
theorem positive_rectangle_of_catalogue {J : Type}
    (c : Sym2 V → ℕ) (Pos : Set V → Prop)
    (A D : Set V) (L : J → Set V) (n : J → ℕ)
    (hmono : ∀ {S T : Set V}, S ⊆ T → Pos S → Pos T)
    (hsplit : ∀ F : J → Set V, Pos (⋃ j, F j) → ∃ j, Pos (F j))
    (hA : Pos (A \ D)) (hDA : D ⊆ A) (hL : ∀ j, L j ⊆ D)
    (hcover : ∀ y ∈ A \ D, ∃ j, ∀ x ∈ L j, c s(x,y) = n j + 1) :
    ∃ (j : J) (R : Set V), L j ⊆ A ∧ R ⊆ A ∧ Pos R ∧
      Disjoint (L j) R ∧ ∀ x ∈ L j, ∀ y ∈ R, c s(x,y) = n j + 1 := by
  let R (j : J) : Set V := {y | y ∈ A \ D ∧
    ∀ x ∈ L j, c s(x,y) = n j + 1}
  have hc : A \ D ⊆ ⋃ j, R j := by
    intro y hy
    obtain ⟨j,hj⟩ := hcover y hy
    exact mem_iUnion.mpr ⟨j,hy,hj⟩
  obtain ⟨j,hj⟩ := hsplit R (hmono hc hA)
  refine ⟨j,R j,(hL j).trans hDA,fun y hy => hy.1.1,hj,?_,?_⟩
  · exact Set.disjoint_left.mpr (fun x hx hy => hy.1.2 (hL j hx))
  · exact fun x hx y hy => hy.2 x hx

/-- A monochromatic rectangle with prescribed minimum left size and
a right side larger than μ. Nonemptiness is included explicitly. -/
def LargeRectangle (c : Sym2 V → ℕ) (θ μ : Cardinal.{0})
    (L R : Set V) (n : ℕ) : Prop :=
  Disjoint L R ∧ θ ≤ #L ∧ μ < #R ∧ L.Nonempty ∧ R.Nonempty ∧
    ∀ x ∈ L, ∀ y ∈ R, c s(x,y) = n + 1

/-- The edge belongs to some full monochromatic rectangle. -/
def InCore (c : Sym2 V → ℕ) (θ μ : Cardinal.{0}) (p : Sym2 V) : Prop :=
  ∃ L R : Set V, ∃ n, LargeRectangle c θ μ L R n ∧
    ∃ x ∈ L, ∃ y ∈ R, p = s(x,y)

noncomputable def prune (c : Sym2 V → ℕ) (θ μ : Cardinal.{0}) (p : Sym2 V) : ℕ := by
  classical
  exact if InCore c θ μ p then c p else 0

theorem prune_eq_of_core (c : Sym2 V → ℕ) (θ μ : Cardinal.{0}) (p : Sym2 V)
    (hp : InCore c θ μ p) : prune c θ μ p = c p := by
  classical
  simp [prune,hp]

theorem prune_positive_original (c : Sym2 V → ℕ) (θ μ : Cardinal.{0})
    (p : Sym2 V) (n : ℕ) (h : prune c θ μ p = n+1) : c p = n+1 := by
  classical
  by_cases hp : InCore c θ μ p
  · simpa [prune,hp] using h
  · simp [prune,hp] at h

/-- All edges of a certifying rectangle survive pruning. -/
theorem rectangle_survives (c : Sym2 V → ℕ) (θ μ : Cardinal.{0})
    {L R : Set V} {n : ℕ} (h : LargeRectangle c θ μ L R n) :
    LargeRectangle (prune c θ μ) θ μ L R n := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  intro x hx y hy
  rw [prune_eq_of_core c θ μ _ ⟨L,R,n,h,x,hx,y,hy,rfl⟩]
  exact h.2.2.2.2.2 x hx y hy

/-- Every edge in the pruned positive graph has a certifying rectangle
in that very graph, not just in the original graph. -/
theorem prune_idempotent (c : Sym2 V → ℕ) (θ μ : Cardinal.{0}) :
    prune (prune c θ μ) θ μ = prune c θ μ := by
  classical
  funext p
  by_cases h : InCore c θ μ p
  · obtain ⟨L,R,n,hr,x,hx,y,hy,he⟩ := h
    exact prune_eq_of_core _ _ _ _ ⟨L,R,n,rectangle_survives c θ μ hr,x,hx,y,hy,he⟩
  · have hz : prune c θ μ p = 0 := by simp [prune,h]
    by_cases h' : InCore (prune c θ μ) θ μ p
    · exact prune_eq_of_core _ _ _ _ h'
    · calc
        prune (prune c θ μ) θ μ p = 0 := by simp [prune,h']
        _ = prune c θ μ p := hz.symm

/-- If rectangles occur in every large set, pruning cannot create a
large zero set or a positive monochromatic triangle. -/
theorem negative_of_hereditary_rectangles (κ μ θ : Cardinal.{0})
    (hκ : μ < κ)
    (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hrect : ∀ A : Set κ.ord.ToType, μ < #A →
      ∃ L R : Set κ.ord.ToType, ∃ n, L ⊆ A ∧ R ⊆ A ∧ LargeRectangle c θ μ L R n) :
    ¬ CardinalCountableColorRamsey κ := by
  intro h
  rcases h (prune c θ μ) with ⟨A,hzero,hA⟩ | ⟨n,x,y,z,hxy,hxz,hyz,h₁,h₂,h₃⟩
  · obtain ⟨L,R,n,hL,hR,hr⟩ := hrect A (by rw [hA]; exact hκ)
    obtain ⟨x,hx⟩ := hr.2.2.2.1
    obtain ⟨y,hy⟩ := hr.2.2.2.2.1
    have hne : x ≠ y := fun he => Set.disjoint_left.mp hr.1 hx (he.symm ▸ hy)
    have he := (rectangle_survives c θ μ hr).2.2.2.2.2 x hx y hy
    exact Nat.succ_ne_zero n (he.symm.trans (hzero x (hL hx) y (hR hy) hne))
  · exact htri n x y z hxy hxz hyz
      (prune_positive_original c θ μ _ n h₁)
      (prune_positive_original c θ μ _ n h₂)
      (prune_positive_original c θ μ _ n h₃)

section Ordered

variable [LinearOrder V] {J : Type}

/-- Each edge is oriented from the earlier vertex to the later one. -/
def rectEdge (L R : J → Set V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => ∃ j, min x y ∈ L j ∧ max x y ∈ R j,
    fun x y => by
      change (∃ j, min x y ∈ L j ∧ max x y ∈ R j) =
        (∃ j, min y x ∈ L j ∧ max y x ∈ R j)
      rw [min_comm x y, max_comm x y]⟩

theorem rectEdge_mk (L R : J → Set V) {x y : V} (h : x < y) :
    rectEdge L R s(x,y) ↔ ∃ j, x ∈ L j ∧ y ∈ R j := by
  change (∃ j, min x y ∈ L j ∧ max x y ∈ R j) ↔ _
  rw [min_eq_left h.le, max_eq_right h.le]

/-- Exactly the three intersections required for a monochromatic
triangle between edges supplied by three possibly different rectangles. -/
def NoRoleCycle (L R : J → Set V) : Prop :=
  ∀ i j k, (L i ∩ L j).Nonempty → (R i ∩ L k).Nonempty →
    (R j ∩ R k).Nonempty → False

theorem rectEdge_triangle (L R : J → Set V) (h : NoRoleCycle L R)
    (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : rectEdge L R s(x,y)) (h₂ : rectEdge L R s(x,z))
    (h₃ : rectEdge L R s(y,z)) : False := by
  have key : ∀ p q r : V, p < q → q < r →
      ({s(p,q), s(p,r), s(q,r)} : Set (Sym2 V)) =
        {s(x,y), s(x,z), s(y,z)} → False := by
    intro p q r hpq hqr he
    have hall : ∀ e ∈ ({s(x,y), s(x,z), s(y,z)} : Set (Sym2 V)),
        rectEdge L R e := by
      intro e hm
      rcases hm with rfl | rfl | rfl <;> assumption
    rw [← he] at hall
    obtain ⟨i,hi,hq⟩ := (rectEdge_mk L R hpq).mp (hall _ (by simp))
    obtain ⟨j,hj,hr⟩ := (rectEdge_mk L R (hpq.trans hqr)).mp (hall _ (by simp))
    obtain ⟨k,hk,hr'⟩ := (rectEdge_mk L R hqr).mp (hall _ (by simp))
    exact h i j k ⟨p,hi,hj⟩ ⟨q,hq,hk⟩ ⟨r,hr,hr'⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact key x y z h1 h3 (by ext; simp)
  · exact key x z y h2 h3 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact key z x y h2 h1 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact key y x z h1 h2 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact key y z x h3 h2 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact key z y x h3 h1 (by ext; simp [Sym2.eq_swap]; tauto)

/-- For separated rectangles the three-intersection test is necessary
as well as sufficient. No requirement on the sizes of the sides enters
this exact local criterion. -/
theorem noRoleCycle_iff_triangleFree (L R : J → Set V)
    (hsep : ∀ i x, x ∈ L i → ∀ y, y ∈ R i → x < y) :
    NoRoleCycle L R ↔
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      rectEdge L R s(x,y) → rectEdge L R s(x,z) →
      rectEdge L R s(y,z) → False := by
  constructor
  · exact rectEdge_triangle L R
  · intro ht i j k h₁ h₂ h₃
    obtain ⟨x,hxi,hxj⟩ := h₁
    obtain ⟨y,hyi,hyk⟩ := h₂
    obtain ⟨z,hzj,hzk⟩ := h₃
    have hxy := hsep i x hxi y hyi
    have hyz := hsep k y hyk z hzk
    have hxz := hxy.trans hyz
    exact ht x y z hxy.ne hxz.ne hyz.ne
      ((rectEdge_mk L R hxy).mpr ⟨i,hxi,hyi⟩)
      ((rectEdge_mk L R hxz).mpr ⟨j,hxj,hzj⟩)
      ((rectEdge_mk L R hyz).mpr ⟨k,hyk,hzk⟩)

/-- Intersecting right sides forbid the cross-role overlap. This
restricts candidate rectangle systems before any cardinal arithmetic. -/
theorem cross_role_disjoint_of_right_overlap (L R : J → Set V)
    (h : NoRoleCycle L R) {i k : J} (hL : (L i).Nonempty)
    (hR : (R i ∩ R k).Nonempty) : Disjoint (R i) (L k) := by
  apply Set.disjoint_left.mpr
  intro x hx hxl
  exact h i i k (by simpa using hL) ⟨x,hx,hxl⟩ hR

/-- One intersecting class of right sides contributes only a single
bipartite cut, regardless of the number of rectangles in the class. -/
theorem bipartite_of_intersecting_rights (L R : J → Set V)
    (h : NoRoleCycle L R) (hL : ∀ i, (L i).Nonempty)
    (hR : ∀ i j, (R i ∩ R j).Nonempty) :
    Disjoint (⋃ i, L i) (⋃ i, R i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact Set.disjoint_left.mp
    (cross_role_disjoint_of_right_overlap L R h (hL j) (hR j i)) hj hi

end Ordered

/-- A direct rectangle-system construction of a negative partition
relation. One need only hit each full-sized set on both sides of a
single rectangle, not contain a whole rectangle in that set. -/
theorem negative_of_role_rectangles (κ : Cardinal.{0}) {J : Type}
    (L R : ℕ → J → Set κ.ord.ToType)
    (hsep : ∀ n i x, x ∈ L n i → ∀ y, y ∈ R n i → x < y)
    (hrole : ∀ n, NoRoleCycle (L n) (R n))
    (hhit : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ n i, (A ∩ L n i).Nonempty ∧ (A ∩ R n i).Nonempty) :
    ¬ CardinalCountableColorRamsey κ := by
  apply CoordinateCollision.negative_of_cover κ
    (fun n => rectEdge (L n) (R n))
  · intro n
    exact rectEdge_triangle (L n) (R n) (hrole n)
  · intro A hA
    obtain ⟨n,i,⟨x,hx,hxl⟩,⟨y,hy,hyr⟩⟩ := hhit A hA
    have hlt := hsep n i x hxl y hyr
    exact ⟨n,x,hx,y,hy,hlt.ne,(rectEdge_mk _ _ hlt).mpr ⟨i,hxl,hyr⟩⟩

end Erdos1168.RectangleCore

#print axioms Erdos1168.RectangleCore.positive_rectangle_of_catalogue
#print axioms Erdos1168.RectangleCore.rectangle_survives
#print axioms Erdos1168.RectangleCore.prune_idempotent
#print axioms Erdos1168.RectangleCore.negative_of_hereditary_rectangles

#print axioms Erdos1168.RectangleCore.noRoleCycle_iff_triangleFree
#print axioms Erdos1168.RectangleCore.negative_of_role_rectangles

#print axioms Erdos1168.RectangleCore.cross_role_disjoint_of_right_overlap
#print axioms Erdos1168.RectangleCore.bipartite_of_intersecting_rights
