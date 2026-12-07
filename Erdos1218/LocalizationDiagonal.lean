module

public import Erdos1218.FilterLocalization

/-! # Scheduled diagonal obstruction for localization

A schedule can expose increasingly many members of a proposed covering
family at each coordinate, provided their total possible width remains
strictly smaller than the coordinate alphabet. The resulting row avoids
each slalom eventually, not just on a single large-coordinate witness.
-/

@[expose] public section

open Cardinal Ordinal Set Filter
open Erdos1168.FilterLocalization
universe u
namespace Erdos1168.LocalizationDiagonal
variable {I : Type u} (L : Filter I)

/-- A schedule of indices with eventually active labels and pointwise
capacity smaller than the corresponding coordinate alphabet. -/
def DiagonalSchedule (X : I → Type u) (μ : I → Cardinal.{u})
    (K : Type u) (E : I → Set K) : Prop :=
  (∀ i, #(E i) * μ i < #(X i)) ∧
    ∀ k : K, ∀ᶠ i in L, k ∈ E i


theorem scheduled_avoidance (X : I → Type u) (μ : I → Cardinal.{u})
    (K : Type u) (E : I → Set K) (hE : DiagonalSchedule (L := L) X μ K E)
    (A : Type u) (e : A ↪ K) (S : A → ∀ i, Set (X i))
    (hS : ∀ a i, #(S a i) ≤ μ i) :
    ∃ f : ∀ i, X i, ∀ a : A, ∀ᶠ i in L, f i ∉ S a i := by
  classical
  let B (i : I) : Set A := {a | e a ∈ E i}
  let U (i : I) : Set (X i) := ⋃ a : B i, S a.1 i
  have hB (i : I) : #(B i) ≤ #(E i) :=
    mk_le_of_injective (f := fun a : B i => (⟨e a.1, a.2⟩ : E i))
      (fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab)))
  have hU (i : I) : #(U i) < #(X i) := by
    have hmul : #(U i) ≤ #(B i) * μ i :=
      (mk_iUnion_le (fun a : B i => S a.1 i)).trans
        (mul_le_mul' le_rfl (ciSup_le' (fun a : B i => hS a.1 i)))
    exact (hmul.trans (mul_le_mul' (hB i) le_rfl)).trans_lt (hE.1 i)
  have fresh (i : I) : ∃ x : X i, x ∉ U i := by
    by_contra! h
    have hs : (Set.univ : Set (X i)) ⊆ U i := fun x _ => h x
    have hle := mk_le_mk_of_subset hs
    rw [mk_univ] at hle
    exact (not_le_of_gt (hU i)) hle
  choose f hf using fresh
  refine ⟨f, ?_⟩
  intro a
  filter_upwards [hE.2 (e a)] with i hi
  intro hmem
  apply hf i
  exact Set.mem_iUnion.mpr ⟨(⟨a, hi⟩ : B i), hmem⟩

/-- A schedule on an index set of size at least κ excludes every cover
with at most κ slaloms, for every nontrivial filter. -/
theorem not_hasLoc_of_schedule [NeBot L]
    (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (K : Type u) (hK : κ ≤ #K) (E : I → Set K)
    (hE : DiagonalSchedule (L := L) X μ K E) :
    ¬ HasLoc (L := L) X μ κ := by
  classical
  rintro ⟨A, S, hA, hS, hcov⟩
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hA.trans hK)
  obtain ⟨f, hf⟩ := scheduled_avoidance (L := L) X μ K E hE A e S hS
  obtain ⟨a, ha⟩ := hcov f
  obtain ⟨i, hi, hn⟩ := (ha.and (hf a)).exists
  exact hn hi

/-- Domination by initial segments is likewise impossible when their
cardinal widths obey the same schedule. -/
theorem not_hasDom_of_schedule [NeBot L]
    (X : I → Type u) [∀ i, Preorder (X i)] (μ : I → Cardinal.{u})
    (κ : Cardinal.{u}) (K : Type u) (hK : κ ≤ #K)
    (E : I → Set K) (hE : DiagonalSchedule (L := L) X μ K E)
    (hcap : ∀ i (x : X i), #(Iio x) ≤ μ i) :
    ¬ HasDom (L := L) X κ := by
  intro h
  apply not_hasLoc_of_schedule (L := L) X μ κ K hK E hE
  obtain ⟨A, g, hA, hg⟩ := h
  exact ⟨A, fun a i => Iio (g a i), hA, fun a i => hcap i (g a i), hg⟩

end Erdos1168.LocalizationDiagonal

#print axioms Erdos1168.LocalizationDiagonal.scheduled_avoidance
#print axioms Erdos1168.LocalizationDiagonal.not_hasLoc_of_schedule
#print axioms Erdos1168.LocalizationDiagonal.not_hasDom_of_schedule
