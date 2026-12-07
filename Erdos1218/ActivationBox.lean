module

public import Erdos1218.RadoReduction

/-! # Exact activation criterion for robust row selection

The permitted rows may be chosen independently at every vertex and
coordinate. The obstruction is exactly a full-sized collection of
vertices admitting a row in one independent box. This isolates the
actual row-selection gap without requiring a global cofinal envelope
family or an infinitely-often hit by an individual label. -/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.ActivationBox

/-- A box whose coordinate sets are independent in the local graphs. -/
def IndependentBox (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (D : ∀ n, Set (X n)) : Prop :=
  ∀ n x, x ∈ D n → ∀ y, y ∈ D n → ¬ adj n x y

/-- Vertices at which an allowed row can be selected inside a given box. -/
def BadVertices (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (D : ∀ n, Set (X n)) : Set Vtx :=
  {β | ∀ n, ∃ x, x ∈ P β n ∧ x ∈ D n}

/-- Every independent box permits allowed selections at fewer than κ vertices. -/
def SmallBadBoxes (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (P : Vtx → ∀ n, Set (X n)) : Prop :=
  ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
    #(BadVertices X P D) < ℵ_ (ω + 1)

/-- Every row selection from the allowed sets has an edge on every full-sized set. -/
def EverySelectionWorks (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (P : Vtx → ∀ n, Set (X n)) : Prop :=
  ∀ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) →
    ∀ Y : Set Vtx, #Y = ℵ_ (ω + 1) →
      ∃ (n : ℕ) (x : Vtx), x ∈ Y ∧
        ∃ y ∈ Y, x ≠ y ∧ adj n (r x n) (r y n)


theorem every_selection_iff_small_bad_boxes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty) :
    EverySelectionWorks X adj P ↔ SmallBadBoxes X adj P := by
  classical
  constructor
  · intro h D hD
    by_contra! hlarge
    let B := BadVertices X P D
    have hle : #B ≤ ℵ_ (ω + 1) := by
      have h := mk_le_mk_of_subset (show B ⊆ (Set.univ : Set Vtx) from subset_univ B)
      rwa [mk_univ, mk_Vtx] at h
    have hB : #B = ℵ_ (ω + 1) := le_antisymm hle hlarge
    have hf (β : Vtx) (n : ℕ) :
        ∃ x : X n, x ∈ P β n ∧ (β ∈ B → x ∈ D n) := by
      by_cases hb : β ∈ B
      · obtain ⟨x, hx, hd⟩ := hb n
        exact ⟨x, hx, fun _ => hd⟩
      · obtain ⟨x, hx⟩ := hne β n
        exact ⟨x, hx, fun h => (hb h).elim⟩
    choose r hr using hf
    obtain ⟨n, x, hx, y, hy, _, hadj⟩ :=
      h r (fun β n => (hr β n).1) B hB
    exact hD n _ ((hr x n).2 hx) _ ((hr y n).2 hy) hadj
  · intro h r hr Y hY
    by_contra! hn
    let D (n : ℕ) : Set (X n) := {x | ∃ β ∈ Y, r β n = x}
    have hD : IndependentBox X adj D := by
      intro n p hp q hq hpq
      obtain ⟨β, hβ, rfl⟩ := hp
      obtain ⟨γ, hγ, rfl⟩ := hq
      by_cases he : β = γ
      · subst γ
        exact hirr n _ hpq
      · exact hn n β hβ γ hγ he hpq
    have hsub : Y ⊆ BadVertices X P D := by
      intro β hβ n
      exact ⟨r β n, hr β n, ⟨β, hβ, rfl⟩⟩
    have hle := mk_le_mk_of_subset hsub
    rw [hY] at hle
    exact (not_le_of_gt (h D hD)) hle

theorem negative_of_small_bad_boxes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty)
    (hbox : SmallBadBoxes X adj P) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  have h := (every_selection_iff_small_bad_boxes X adj hirr P hne).mpr hbox
  choose r hr using hne
  let edge (n : ℕ) : Sym2 Vtx → Prop :=
    Sym2.lift ⟨fun x y => adj n (r x n) (r y n),
      fun x y => propext (hsym n (r x n) (r y n))⟩
  have he (n : ℕ) (x y : Vtx) :
      edge n s(x,y) ↔ adj n (r x n) (r y n) := Iff.rfl
  apply Erdos1168.CoordinateCollision.negative_of_cover (ℵ_ (ω + 1)) edge
  · intro n x y z _ _ _ h₁ h₂ h₃
    exact htri n _ _ _ ((he n x y).mp h₁) ((he n x z).mp h₂) ((he n y z).mp h₃)
  · intro Y hY
    obtain ⟨n, x, hx, y, hy, hxy, hxyadj⟩ := h r hr Y hY
    exact ⟨n, x, hx, y, hy, hxy, (he n x y).mpr hxyadj⟩

theorem negative_of_tail_active_union
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hsym : ∀ n x y, adj n x y ↔ adj n y x)
    (hirr : ∀ n x, ¬ adj n x x)
    (htri : ∀ n x y z, adj n x y → adj n x z → adj n y z → False)
    (A : Type) (H : A → ∀ n, Set (X n))
    (active : Vtx → ℕ → Set A)
    (havoid : ∀ β n, ∃ x : X n, ∀ a ∈ active β n, x ∉ H a n)
    (hcover : ∀ D : ∀ n, Set (X n), IndependentBox X adj D →
      ∃ t : Vtx, ∀ β : Vtx, t < β →
        ∃ n : ℕ, ∀ x ∈ D n, ∃ a ∈ active β n, x ∈ H a n) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  let P (β : Vtx) (n : ℕ) : Set (X n) :=
    {x | ∀ a ∈ active β n, x ∉ H a n}
  apply negative_of_small_bad_boxes X adj hsym hirr htri P havoid
  intro D hD
  obtain ⟨t, ht⟩ := hcover D hD
  have hsub : BadVertices X P D ⊆ Iic t := by
    intro β hβ
    change β ≤ t
    apply le_of_not_gt
    intro hlt
    obtain ⟨n, hn⟩ := ht β hlt
    obtain ⟨x, hx, hd⟩ := hβ n
    obtain ⟨a, ha, hxa⟩ := hn x hd
    exact hx a ha hxa
  have hlt : #(Iic t) < ℵ_ (ω + 1) := by
    have h := mk_Iic_lt t (by rw [mk_Vtx, type_toType])
      (by rw [mk_Vtx]; exact aleph0_le_aleph _)
    rwa [mk_Vtx] at h
  exact (mk_le_mk_of_subset hsub).trans_lt hlt

end Erdos1168.ActivationBox

#print axioms Erdos1168.ActivationBox.every_selection_iff_small_bad_boxes
#print axioms Erdos1168.ActivationBox.negative_of_small_bad_boxes
#print axioms Erdos1168.ActivationBox.negative_of_tail_active_union
