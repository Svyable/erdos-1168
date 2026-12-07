module

public import Erdos1218.RadoReduction

/-! # Stability obstruction to activation-family constructions

For small coordinate alphabets, if the membership of each possible
value eventually stabilizes as the vertex grows, the regularity of
aleph_(omega+1) bounds all the stabilization stages. There is a single
row allowed on a tail of the vertices. In particular eventual
coordinatewise monotonicity cannot give robust arbitrary-row selection.
This is an obstruction to a construction method, not a positive
partition theorem or a disproof of the original negative relation. -/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.RadoReduction

namespace Erdos1168.ActivationStability

private theorem cof_vtx : Order.cof Vtx = ℵ_ (ω + 1) := by
  rw [Ordinal.cof_toType, ← succ_aleph_omega,
    (isRegular_succ (aleph0_le_aleph ω)).cof_ord]

private theorem bound_range {A : Type} (hA : #A < ℵ_ (ω + 1))
    (f : A → Vtx) : ∃ t : Vtx, ∀ a, f a < t := by
  classical
  by_contra! hn
  have hcof : IsCofinal (range f) := fun t => by
    obtain ⟨a, ha⟩ := hn t
    exact ⟨f a, mem_range_self a, ha⟩
  have h := Order.cof_le hcof
  rw [cof_vtx] at h
  exact (not_le_of_gt hA) (h.trans mk_range_le)

/-- Pointwise eventual membership stability collapses to a common tail row. -/
theorem tail_common_row_of_stable
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hstable : ∀ n (x : X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → (x ∈ P β n ↔ x ∈ P t n)) :
    ∃ f : (∀ n, X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → ∀ n, f n ∈ P β n := by
  classical
  have hpoint (n : ℕ) : ∃ x : X n, ∃ t : Vtx,
      ∀ β : Vtx, t < β → x ∈ P β n := by
    choose q hq using hstable n
    obtain ⟨t, ht⟩ := bound_range (hX n) q
    obtain ⟨x, hx⟩ := hne t n
    exact ⟨x, t, fun β hβ =>
      (hq x β ((ht x).trans hβ)).2 ((hq x t (ht x)).1 hx)⟩
  choose f t hf using hpoint
  have hnat : #ℕ < ℵ_ (ω + 1) := by
    rw [Cardinal.mk_nat, ← succ_aleph_omega]
    exact (aleph0_le_aleph ω).trans_lt (Order.lt_succ _)
  obtain ⟨b, hb⟩ := bound_range hnat t
  exact ⟨f, b, fun β hβ n => hf n β ((hb n).trans hβ)⟩

/-- An eventually decreasing local family automatically stabilizes
membership of every point, even if the start of monotonicity varies by n. -/
theorem tail_common_row_of_antitone
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hmono : ∀ n : ℕ, ∃ t : Vtx, ∀ β γ : Vtx,
      t ≤ β → β ≤ γ → P γ n ⊆ P β n) :
    ∃ f : (∀ n, X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → ∀ n, f n ∈ P β n := by
  classical
  apply tail_common_row_of_stable X P hX hne
  intro n x
  obtain ⟨t, ht⟩ := hmono n
  by_cases h : ∀ β : Vtx, t ≤ β → x ∈ P β n
  · exact ⟨t, fun β hβ => ⟨fun _ => h t le_rfl, fun _ => h β hβ.le⟩⟩
  · push_neg at h
    obtain ⟨γ, hγ, hx⟩ := h
    refine ⟨γ, fun β hβ => ⟨fun hmem => ht γ β hγ hβ.le hmem, ?_⟩⟩
    intro hmem
    exact (hx hmem).elim

/-- The common row yields an allowed selection that defeats the intended
robustness criterion for any irreflexive local graphs. -/
theorem bad_selection_of_stable
    (X : ℕ → Type) (P : Vtx → ∀ n, Set (X n))
    (hX : ∀ n : ℕ, #(X n) < ℵ_ (ω + 1))
    (hne : ∀ β n, (P β n).Nonempty)
    (hstable : ∀ n (x : X n), ∃ t : Vtx,
      ∀ β : Vtx, t < β → (x ∈ P β n ↔ x ∈ P t n))
    (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x) :
    ∃ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) ∧
      ∃ Y : Set Vtx, #Y = ℵ_ (ω + 1) ∧
        ∀ n x, x ∈ Y → ∀ y, y ∈ Y → ¬ adj n (r x n) (r y n) := by
  classical
  obtain ⟨f, t, hf⟩ := tail_common_row_of_stable X P hX hne hstable
  let r (β : Vtx) (n : ℕ) : X n :=
    if t < β then f n else (hne β n).choose
  have hr (β : Vtx) (n : ℕ) : r β n ∈ P β n := by
    by_cases h : t < β
    · simpa only [r, if_pos h] using hf β h n
    · simpa only [r, if_neg h] using (hne β n).choose_spec
  let Y : Set Vtx := Ioi t
  have hYcof : IsCofinal Y := fun a => by
    obtain ⟨β, _, hβ⟩ := exists_later (Set.univ : Set Vtx)
      (by rw [mk_univ, mk_Vtx]) (max a t)
    exact ⟨β, Set.mem_Ioi.mpr ((le_max_right _ _).trans_lt hβ),
      ((le_max_left _ _).trans_lt hβ).le⟩
  have hlo := Order.cof_le hYcof
  rw [cof_vtx] at hlo
  have hhi := mk_le_mk_of_subset (show Y ⊆ (Set.univ : Set Vtx) from subset_univ Y)
  rw [mk_univ, mk_Vtx] at hhi
  refine ⟨r, hr, Y, le_antisymm hhi hlo, ?_⟩
  intro n x hx y hy
  have hx' : t < x := Set.mem_Ioi.mp hx
  have hy' : t < y := Set.mem_Ioi.mp hy
  simpa only [r, if_pos hx', if_pos hy'] using hirr n (f n)

end Erdos1168.ActivationStability

#print axioms Erdos1168.ActivationStability.tail_common_row_of_stable
#print axioms Erdos1168.ActivationStability.tail_common_row_of_antitone
#print axioms Erdos1168.ActivationStability.bad_selection_of_stable
