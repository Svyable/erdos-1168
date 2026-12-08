module

public import Erdos1218.RainbowClique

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
    ∃ j (R : Set V), L j ⊆ A ∧ R ⊆ A ∧ Pos R ∧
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
    · simp [prune,h']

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

end Erdos1168.RectangleCore

#print axioms Erdos1168.RectangleCore.positive_rectangle_of_catalogue
#print axioms Erdos1168.RectangleCore.rectangle_survives
#print axioms Erdos1168.RectangleCore.prune_idempotent
#print axioms Erdos1168.RectangleCore.negative_of_hereditary_rectangles
