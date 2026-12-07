module

public import Erdos1218.ActivationBox

/-! # Noncofinal local envelopes obstruct robust activation

Even genuinely nonmonotone schedules fail if at all but a small
product of exceptional coordinates an independent set meets every
allowed set. This does not require membership stability, and the
exceptional coordinates need not be finite. -/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.RadoReduction
open Erdos1168.ActivationBox

namespace Erdos1168.EnvelopeObstruction

private theorem cof_vtx : Order.cof Vtx = ℵ_ (ω + 1) := by
  rw [Ordinal.cof_toType, ← succ_aleph_omega,
    (isRegular_succ (aleph0_le_aleph ω)).cof_ord]

theorem bad_selection_of_independent_hits
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (P : Vtx → ∀ n, Set (X n)) (hne : ∀ β n, (P β n).Nonempty)
    (J : Set ℕ) (hJ : #(∀ j : J, X j.1) < ℵ_ (ω + 1))
    (D : ∀ n, Set (X n))
    (hD : ∀ n : ℕ, n ∉ J → ∀ x ∈ D n, ∀ y ∈ D n, ¬ adj n x y)
    (hhit : ∀ n : ℕ, n ∉ J → ∀ β : Vtx, ∃ x, x ∈ P β n ∧ x ∈ D n) :
    ∃ r : Vtx → ∀ n, X n, (∀ β n, r β n ∈ P β n) ∧
      ∃ Y : Set Vtx, #Y = ℵ_ (ω + 1) ∧
        ∀ n x, x ∈ Y → ∀ y, y ∈ Y → ¬ adj n (r x n) (r y n) := by
  classical
  have hex (β : Vtx) (n : ℕ) :
      ∃ x : X n, x ∈ P β n ∧ (n ∉ J → x ∈ D n) := by
    by_cases hn : n ∈ J
    · obtain ⟨x, hx⟩ := hne β n
      exact ⟨x, hx, fun h => (h hn).elim⟩
    · obtain ⟨x, hx, hd⟩ := hhit n hn β
      exact ⟨x, hx, fun _ => hd⟩
  choose r hr using hex
  let code (β : Vtx) : ∀ j : J, X j.1 := fun j => r β j.1
  obtain ⟨c, hc⟩ := cofinal_color code (by rw [cof_vtx]; exact hJ)
  let Y : Set Vtx := {β | code β = c}
  have hYcof : IsCofinal Y := fun t => by
    obtain ⟨β, hβ, he⟩ := hc t
    exact ⟨β, he, hβ.le⟩
  have hlo := Order.cof_le hYcof
  rw [cof_vtx] at hlo
  have hhi := mk_le_mk_of_subset (show Y ⊆ (Set.univ : Set Vtx) from subset_univ Y)
  rw [mk_univ, mk_Vtx] at hhi
  refine ⟨r, fun β n => (hr β n).1, Y, le_antisymm hhi hlo, ?_⟩
  intro n x hx y hy
  by_cases hn : n ∈ J
  · have hx' : code x = c := hx
    have hy' : code y = c := hy
    have he : r x n = r y n :=
      (congrFun hx' ⟨n, hn⟩).trans (congrFun hy' ⟨n, hn⟩).symm
    rw [he]
    exact hirr n (r y n)
  · exact hD n hn _ ((hr x n).2 hn) _ ((hr y n).2 hn)

theorem not_every_selection_of_noncofinal_envelopes
    (X : ℕ → Type) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (U : Vtx → ∀ n, Set (X n)) (hproper : ∀ β n, ∃ x, x ∉ U β n)
    (J : Set ℕ) (hJ : #(∀ j : J, X j.1) < ℵ_ (ω + 1))
    (hfail : ∀ n : ℕ, n ∉ J → ∃ D : Set (X n),
      (∀ x ∈ D, ∀ y ∈ D, ¬ adj n x y) ∧ ∀ β : Vtx, ¬ D ⊆ U β n) :
    ¬ EverySelectionWorks X adj (fun β n => (U β n)ᶜ) := by
  classical
  have hex (n : ℕ) : ∃ D : Set (X n),
      (n ∉ J → ∀ x ∈ D, ∀ y ∈ D, ¬ adj n x y) ∧
      (n ∉ J → ∀ β : Vtx, ∃ x, x ∈ (U β n)ᶜ ∧ x ∈ D) := by
    by_cases hn : n ∈ J
    · exact ⟨∅, fun h => (h hn).elim, fun h => (h hn).elim⟩
    · obtain ⟨D, hD, hmiss⟩ := hfail n hn
      refine ⟨D, fun _ => hD, ?_⟩
      intro _ β
      have hh : ∃ x ∈ D, x ∉ U β n := by
        by_contra! h
        exact hmiss β h
      obtain ⟨x, hx, hxu⟩ := hh
      exact ⟨x, hxu, hx⟩
  choose D hD hhit using hex
  have hne (β : Vtx) (n : ℕ) : ((U β n)ᶜ).Nonempty := hproper β n
  obtain ⟨r, hr, Y, hY, hfree⟩ :=
    bad_selection_of_independent_hits X adj hirr (fun β n => (U β n)ᶜ)
      hne J hJ D (fun n => (hD n).1) (fun n => (hD n).2)
  intro hw
  obtain ⟨n, x, hx, y, hy, _, ha⟩ := hw r hr Y hY
  exact hfree n x hx y hy ha

end Erdos1168.EnvelopeObstruction

#print axioms Erdos1168.EnvelopeObstruction.bad_selection_of_independent_hits
#print axioms Erdos1168.EnvelopeObstruction.not_every_selection_of_noncofinal_envelopes
