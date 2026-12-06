module

public import Erdos1218.CaliberAtOmega
public import Erdos1218.SignedSeparation

/-!
# An increasing cover by families which omit a countable pattern

An omitted pattern at each stage provides a row of the signed-separation
coloring. A large zero set would realize all its rows simultaneously.
This is a sufficient hypothesis for the original negative arrow.
-/

@[expose] public section

open Cardinal Set Erdos1168.SignedSeparation

namespace Erdos1168.Caliber

universe u

private theorem enumerate_support {I : Type u} (T : Set I) (hT : #T ≤ ℵ₀) :
    ∃ f : ℕ → Option I, ∀ x, x ∈ T ↔ ∃ n, f n = some x := by
  classical
  have ht : Countable T := by
    first | exact (Cardinal.mk_le_aleph0_iff.mp hT) | exact (Cardinal.mk_le_aleph0_iff.1 hT)
  letI : Encodable T := @Encodable.ofCountable T ht
  refine ⟨fun n => (Encodable.decode T n).map Subtype.val, ?_⟩
  intro x
  constructor
  · intro hx
    let t : T := ⟨x, hx⟩
    exact ⟨Encodable.encode t, by simp [Encodable.encodek, t]⟩
  · rintro ⟨n, hn⟩
    cases he : Encodable.decode T n with
    | none => simp [he] at hn
    | some t =>
      have htx : t.1 = x := Option.some.inj (by simpa only [he, Option.map_some] using hn)
      exact htx ▸ t.2

/-- The chain may contain more than `κ` total assignments in an individual
stage. Each stage must omit at least one countable partial assignment. -/
theorem negative_of_omitting_chain {I : Type u} (κ : Cardinal.{u})
    (F : κ.ord.ToType → Set (Set I)) (hmono : Monotone F)
    (hcover : ∀ B : Set I, ∃ v, B ∈ F v)
    (homit : ∀ v, ¬ Universal ℵ₀ (F v)) :
    ¬ CardinalCountableColorRamsey κ := by
  classical
  have missing (v : κ.ord.ToType) : ∃ D A : Set I, #D ≤ ℵ₀ ∧
      ∀ B ∈ F v, ¬ (∀ x ∈ D, x ∈ B ↔ x ∈ A) := by
    by_contra hn
    apply homit v
    intro D A hD
    by_contra hnone
    exact hn ⟨D, A, hD, fun B hB hag => hnone ⟨B, hB, hag⟩⟩
  choose D A hD omitted using missing
  let pos (v : κ.ord.ToType) := D v ∩ A v
  let neg (v : κ.ord.ToType) := D v \ A v
  have hp (v : κ.ord.ToType) : #(pos v) ≤ ℵ₀ :=
    (mk_le_mk_of_subset (show pos v ⊆ D v from inter_subset_left)).trans (hD v)
  have hn (v : κ.ord.ToType) : #(neg v) ≤ ℵ₀ :=
    (mk_le_mk_of_subset (show neg v ⊆ D v from fun _ ht => ht.1)).trans (hD v)
  choose p hpos using fun v => enumerate_support (pos v) (hp v)
  choose q hneg using fun v => enumerate_support (neg v) (hn v)
  apply negative_of_signed_enumerations κ p q
  · intro v i j t hi hj
    exact ((hneg v t).2 ⟨j, hj⟩).2 (((hpos v t).2 ⟨i, hi⟩).2)
  · intro S hS
    let B : Set I := {t | ∃ v ∈ S, t ∈ pos v}
    obtain ⟨β, hβ⟩ := hcover B
    have htail : ∃ γ ∈ S, β ≤ γ := by
      by_contra! h
      have hsmall := Erdos1218.EHR.mk_Iio_toType_lt β
      exact (not_le_of_gt hsmall) (by rw [← hS]; exact mk_le_mk_of_subset (show S ⊆ Iio β from h))
    obtain ⟨γ, hγ, hle⟩ := htail
    have hex : ∃ t ∈ neg γ, t ∈ B := by
      by_contra! h
      apply omitted γ B (hmono hle hβ)
      intro t ht
      exact ⟨fun hB => by
        by_contra ha
        exact h t ⟨ht, ha⟩ hB, fun ha => ⟨γ, hγ, ht, ha⟩⟩
    obtain ⟨t, ht, v, hv, hvt⟩ := hex
    obtain ⟨i, hi⟩ := (hpos v t).1 hvt
    obtain ⟨j, hj⟩ := (hneg γ t).1 ht
    have hne : v ≠ γ := by
      intro he
      subst v
      exact ht.2 hvt.2
    exact ⟨v, hv, γ, hγ, hne, i, j, t, hi, hj⟩

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.negative_of_omitting_chain
