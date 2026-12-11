module

public import Erdos1218.FCDefs

/-!
# Erdős 1168: the large-continuum case

If `ℵ_(ω+1) ≤ 2 ^ ℵ₀`, the negative relation
`ℵ_(ω+1) ↛ (ℵ_(ω+1), (3)_{ℵ₀})²` holds in ZFC. Code the vertices injectively
by infinite binary sequences and colour a pair by one plus the first index where the
codes differ. No pair gets colour `0`, and three distinct sequences cannot pairwise
differ at one index, because there are only two bits.

This is the classical case `2 ^ cf λ ≥ λ⁺` mentioned in the introduction of
Garti–Hayut–Shelah, *On a problem of Erdős and Hajnal*, arXiv:2502.16625v2,
going back to Erdős–Hajnal–Máté–Rado. No novelty is claimed.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace Erdos1168.LargeContinuum

/-- Distance colour on binary sequences: `0` on equal sequences, otherwise one plus the
least index where they differ. -/
noncomputable def diffColour (f g : ℕ → Bool) : ℕ := by
  classical
  exact if h : ∃ n, f n ≠ g n then Nat.find h + 1 else 0

theorem diffColour_comm (f g : ℕ → Bool) : diffColour f g = diffColour g f := by
  classical
  unfold diffColour
  by_cases h : ∃ n, f n ≠ g n
  · have h' : ∃ n, g n ≠ f n := let ⟨n, hn⟩ := h; ⟨n, Ne.symm hn⟩
    simp only [h, h', ↓reduceDIte]
    have h1 : Nat.find h ≤ Nat.find h' := Nat.find_min' h (Ne.symm (Nat.find_spec h'))
    have h2 : Nat.find h' ≤ Nat.find h := Nat.find_min' h' (Ne.symm (Nat.find_spec h))
    omega
  · have h' : ¬ ∃ n, g n ≠ f n := fun ⟨n, hn⟩ => h ⟨n, Ne.symm hn⟩
    simp only [h, h', ↓reduceDIte]

/-- If two sequences have colour `n + 1`, they differ at index `n`. -/
theorem ne_at_of_diffColour {f g : ℕ → Bool} {n : ℕ} (hc : diffColour f g = n + 1) :
    f n ≠ g n := by
  classical
  unfold diffColour at hc
  by_cases h : ∃ n, f n ≠ g n
  · simp only [h, ↓reduceDIte] at hc
    have hn : Nat.find h = n := by omega
    exact hn ▸ Nat.find_spec h
  · simp only [h, ↓reduceDIte] at hc
    omega

theorem diffColour_ne_zero {f g : ℕ → Bool} (hfg : f ≠ g) : diffColour f g ≠ 0 := by
  classical
  have h : ∃ n, f n ≠ g n := Function.ne_iff.mp hfg
  unfold diffColour
  simp only [h, ↓reduceDIte]
  omega

/-- The colouring of pairs induced by a coding of the vertices by binary sequences. -/
noncomputable def colouring {T : Type u} (e : T → ℕ → Bool) : Sym2 T → ℕ :=
  Sym2.lift ⟨fun a b => diffColour (e a) (e b), fun a b => diffColour_comm (e a) (e b)⟩

@[simp] theorem colouring_mk {T : Type u} (e : T → ℕ → Bool) (a b : T) :
    colouring e s(a, b) = diffColour (e a) (e b) := rfl

/-- Three bits cannot be pairwise distinct. -/
theorem not_three_distinct_bits (a b c : Bool) : ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  cases a <;> cases b <;> cases c <;> simp

/-- Any cardinal above `1` whose initial-ordinal type embeds into binary sequences
fails the partition relation `κ → (κ, (3)_{ℵ₀})²`. -/
theorem not_ramsey_of_injective {κ : Cardinal.{u}} (hκ : 1 < κ)
    (e : κ.ord.ToType → ℕ → Bool) (he : Function.Injective e) :
    ¬ CardinalCountableColorRamsey κ := by
  intro h
  rcases h (colouring e) with ⟨A, hzero, hA⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩
  · have hA1 : 1 < #A := by rw [hA]; exact hκ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := (Cardinal.one_lt_iff_nontrivial.mp hA1).exists_pair_ne
    have hxy : x ≠ y := fun eq => hne (Subtype.ext eq)
    have h0 := hzero x hx y hy hxy
    rw [colouring_mk] at h0
    exact diffColour_ne_zero (he.ne hxy) h0
  · rw [colouring_mk] at h1 h2 h3
    exact not_three_distinct_bits (e x n) (e y n) (e z n)
      ⟨ne_at_of_diffColour h1, ne_at_of_diffColour h2, ne_at_of_diffColour h3⟩

theorem mk_nat_bool : #(ℕ → Bool) = (2 : Cardinal.{0}) ^ ℵ₀ := by
  rw [← Cardinal.mk_bool, ← Cardinal.mk_nat, Cardinal.power_def]

/-- **Large-continuum case of Erdős 1168.** -/
theorem negative_of_le_continuum.{v} (hc : ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  have hlift : (ℵ_ (ω + 1) : Cardinal.{v}) = Cardinal.lift.{v} (ℵ_ (ω + 1) : Cardinal.{0}) := by
    simp only [Cardinal.lift_aleph, Ordinal.lift_add, Ordinal.lift_omega0, Ordinal.lift_one]
  have hle : Cardinal.lift.{0} #((ℵ_ (ω + 1) : Cardinal.{v}).ord.ToType) ≤
      Cardinal.lift.{v} #(ℕ → Bool) := by
    rw [Cardinal.mk_ord_toType, Cardinal.lift_uzero, mk_nat_bool, hlift]
    exact Cardinal.lift_le.mpr hc
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
  have hone : (1 : Cardinal.{v}) < ℵ_ (ω + 1) :=
    Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _)
  exact not_ramsey_of_injective hone e e.injective

end Erdos1168.LargeContinuum

#print axioms Erdos1168.LargeContinuum.negative_of_le_continuum
