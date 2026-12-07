module

public import Erdos1218.CountableHull
public import TauCeti.SetTheory.Cardinal.AlephOne

public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.Caliber

variable {I : Type} (r : I → Ordinal.{0})

/-- For countable fibres, the bounded rank tests are cofinal among countable tests. -/
theorem approximates_iff_rank_tests (hr : ∀ x, r x < ω₁)
    (hf : ∀ o < ω₁, (r ⁻¹' {o}).Countable) (H : Set (Set I)) (B : Set I) :
    Approximates H B ↔
      ∀ β < ω₁, ∃ C ∈ H, ∀ x, r x < β → (x ∈ C ↔ x ∈ B) := by
  constructor
  · intro h β hβ
    have hc := TauCeti.countable_preimage_Iio_of_lt_omega_one hβ
      (fun o ho => hf o (ho.trans hβ))
    obtain ⟨C, hC, ha⟩ := h _ (Cardinal.le_aleph0_iff_set_countable.2 hc)
    exact ⟨C, hC, fun x hx => ha x hx⟩
  · intro h D hD
    obtain ⟨β, hβ, hb⟩ := (Cardinal.le_aleph0_iff_set_countable.1 hD
      ).exists_lt_omega_one_forall_lt (fun x _ => hr x)
    obtain ⟨C, hC, ha⟩ := h β hβ
    exact ⟨C, hC, fun x hx => ha x (hb x hx)⟩

/-- One assignment per countable ordinal suffices to witness any hull point. -/
theorem approximates_has_rank_witnesses (hr : ∀ x, r x < ω₁)
    (hf : ∀ o < ω₁, (r ⁻¹' {o}).Countable) {H : Set (Set I)} {B : Set I}
    (h : Approximates H B) :
    ∃ f : Iio (ω₁ : Ordinal.{0}) → Set I, range f ⊆ H ∧ Approximates (range f) B := by
  have he := (approximates_iff_rank_tests r hr hf H B).1 h
  have hw (β : Iio (ω₁ : Ordinal.{0})) := he β.1 β.2
  choose f hfH ha using hw
  refine ⟨f, ?_, (approximates_iff_rank_tests r hr hf _ B).2 ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact hfH β
  · intro β hβ
    exact ⟨f ⟨β, hβ⟩, mem_range_self _, ha ⟨β, hβ⟩⟩

/-- The full initial-segment family approximates the all-ones assignment. -/
theorem approximates_rank_segments (hr : ∀ x, r x < ω₁) :
    Approximates (range (fun β : Iio (ω₁ : Ordinal.{0}) => r ⁻¹' Iio β.1)) Set.univ := by
  intro D hD
  obtain ⟨β, hβ, hb⟩ := (Cardinal.le_aleph0_iff_set_countable.1 hD
    ).exists_lt_omega_one_forall_lt (fun x _ => hr x)
  exact ⟨_, ⟨⟨β, hβ⟩, rfl⟩, fun x hx => iff_of_true (hb x hx) (mem_univ x)⟩

/-- For a cofinal rank, a single coordinate defeats any sequence of initial segments. -/
theorem not_approximates_seq_rank_segments
    (hcof : ∀ β < ω₁, ∃ x, β ≤ r x) (f : ℕ → Iio (ω₁ : Ordinal.{0})) :
    ¬ Approximates (range (fun n => r ⁻¹' Iio (f n).1)) Set.univ := by
  let β := ⨆ n, (f n).1
  have hβ : β < ω₁ := Ordinal.iSup_lt_omega_one fun n => (f n).2
  obtain ⟨x, hx⟩ := hcof β hβ
  intro h
  obtain ⟨_, ⟨n, rfl⟩, ha⟩ := h {x}
    (Cardinal.le_aleph0_iff_set_countable.2 (countable_singleton x))
  have hlt : r x < (f n).1 := (ha x (mem_singleton x)).2 (mem_univ x)
  exact (not_lt_of_ge ((Ordinal.le_iSup (fun k => (f k).1) n).trans hx)) hlt

end Erdos1168.Caliber
