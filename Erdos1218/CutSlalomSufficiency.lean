module

public import Erdos1218.EHR1168
public import Erdos1218.CoordinateCollision
public import Erdos1218.FiniteLocalization

/-!
# Cut localization implies the negative relation at aleph omega successor

A family of narrow cut slaloms lets us choose ordered pairs with
identical membership signatures relative to earlier slaloms. The
least-adjacency rule turns their shift collisions into the required
countable coloring. No tree-prefix or row-injectivity hypothesis.

This is an application of the independent finite-gap localization
theorem, not an unconditional solution of Erdős 1168.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.FiniteLocalization

namespace Erdos1168.CutSlalom

section Scheduling

variable {A : Type}

abbrev Earlier (index : A ↪ Vtx) (β : Vtx) :=
  {a : A // index a < β}

theorem mk_earlier_le (index : A ↪ Vtx) (β : Vtx) :
    #(Earlier index β) ≤ ℵ_ ω := by
  have h : #(Earlier index β) ≤ #(Iio β) :=
    mk_le_of_injective (f := fun a : Earlier index β => (⟨index a.1, a.2⟩ : Iio β))
      (fun a b he => Subtype.ext (index.injective (congrArg Subtype.val he)))
  refine h.trans (Order.lt_succ_iff.mp ?_)
  rw [succ_aleph_omega]
  exact mk_Iio_toType_lt β

noncomputable def earlierSlot (index : A ↪ Vtx) (β : Vtx) : Earlier index β ↪ Slot :=
  ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact mk_earlier_le index β)).some

abbrev Active (index : A ↪ Vtx) (β : Vtx) (n : ℕ) :=
  {a : Earlier index β // earlierSlot index β a < cut n}

theorem mk_active_le (index : A ↪ Vtx) (β : Vtx) (n : ℕ) :
    #(Active index β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective
    (f := fun a : Active index β n => (⟨earlierSlot index β a.1, a.2⟩ : Iio (cut n)))
    (fun a b h => Subtype.ext ((earlierSlot index β).injective (congrArg Subtype.val h)))

theorem cut_strictMono : StrictMono cut := by
  have h (n : ℕ) : typein (α := Slot) (· < ·) (cut n) =
      (ℵ_ (n : Ordinal) : Cardinal.{0}).ord := by
    rw [cut, typein_enum]
  intro m n hmn
  rw [← typein_lt_typein (α := Slot) (· < ·), h, h, ord_lt_ord, aleph_lt_aleph]
  exact_mod_cast hmn

end Scheduling

/-- More points than binary signatures: two ordered endpoints agree on
every cut in a small family. -/
theorem same_signature_pair {X : Type} [LinearOrder X] (μ : Cardinal.{0})
    (U : Set (Set X)) (hU : #U ≤ μ) (hX : (2 : Cardinal) ^ μ < #X) :
    ∃ a b : X, a < b ∧ ∀ D ∈ U, (a ∈ D ↔ b ∈ D) := by
  classical
  let sig (x : X) : U → Bool := fun D => decide (x ∈ D.1)
  have hsmall : #(U → Bool) ≤ (2 : Cardinal) ^ μ := by
    rw [mk_arrow, mk_bool]
    simpa using power_le_power_left
      (by exact (zero_lt_one.trans Cardinal.one_lt_two).ne' :
        (2 : Cardinal.{0}) ≠ 0) hU
  have hex : ∃ a b : X, a ≠ b ∧ sig a = sig b := by
    by_contra! hn
    have hi : Function.Injective sig := by
      intro a b he
      by_contra hne
      exact hn a b hne he
    exact (not_le_of_gt hX) ((mk_le_of_injective hi).trans hsmall)
  obtain ⟨a, b, hne, he⟩ := hex
  have hsame (D : Set X) (hD : D ∈ U) : a ∈ D ↔ b ∈ D := by
    have hh := congrFun he ⟨D, hD⟩
    change decide (a ∈ D) = decide (b ∈ D) at hh
    by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;> simp_all
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨a, b, hab, hsame⟩
  · exact ⟨b, a, hba, fun D hD => (hsame D hD).symm⟩

/-- The elementary shift relation on ordered pairs, applied to any three
ordered pairs. Each positive color class of the resulting pullback is
triangle-free. -/
theorem no_shift_triangle {X : Type} [LinearOrder X]
    {a b c d e f : X} (hab : a < b) (hcd : c < d) (hef : e < f)
    (h₁ : b = c ∨ d = a) (h₂ : b = e ∨ f = a) (h₃ : d = e ∨ f = c) :
    False := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    grind

/-- The direct cut-slalom criterion. The alphabet need only be large
relative to the width; its cardinal may vary arbitrarily with n. -/
theorem negative_of_cut_localization (X : ℕ → Type)
    [∀ n, LinearOrder (X n)]
    (μ : ℕ → Cardinal.{0})
    (hμ : ∀ n : ℕ, ℵ_ (n : Ordinal) ≤ μ n)
    (hX : ∀ n, (2 : Cardinal) ^ μ n < #(X n))
    (hLoc : HasLoc (fun n => Set (X n)) μ (ℵ_ (ω + 1))) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  obtain ⟨A, F, hA, hsmall, hcov⟩ := hLoc
  have hA' : #A ≤ #Vtx := by rw [mk_Vtx]; exact hA
  obtain ⟨index⟩ := (Cardinal.le_def _ _).mp hA'
  have hpair (β : Vtx) (n : ℕ) :
      ∃ a b : X n, a < b ∧ ∀ (i : Active index β n) (D : Set (X n)),
        D ∈ F i.1.1 n → (a ∈ D ↔ b ∈ D) := by
    let U : Set (Set (X n)) := ⋃ i : Active index β n, F i.1.1 n
    have hμinf : ℵ₀ ≤ μ n := (aleph0_le_aleph _).trans (hμ n)
    have hU : #U ≤ μ n :=
      (mk_iUnion_le_mul (fun i : Active index β n => F i.1.1 n)
        (fun i => hsmall i.1.1 n)).trans
        ((mul_le_mul' ((mk_active_le index β n).trans (hμ n)) le_rfl).trans
          (mul_eq_self hμinf).le)
    obtain ⟨a, b, hab, hs⟩ := same_signature_pair (μ n) U hU (hX n)
    exact ⟨a, b, hab, fun i D hD => hs D (mem_iUnion.mpr ⟨i, hD⟩)⟩
  choose a b hab hs using hpair
  let adj (n : ℕ) : Sym2 Vtx → Prop :=
    Sym2.lift ⟨fun x y => b x n = a y n ∨ b y n = a x n,
      fun x y => propext or_comm⟩
  have adj_iff (n : ℕ) (x y : Vtx) :
      adj n s(x, y) ↔ b x n = a y n ∨ b y n = a x n := Iff.rfl
  apply Erdos1168.CoordinateCollision.negative_of_cover (ℵ_ (ω + 1)) adj
  · intro n x y z _ _ _ h₁ h₂ h₃
    exact no_shift_triangle (hab x n) (hab y n) (hab z n)
      ((adj_iff n x y).mp h₁) ((adj_iff n x z).mp h₂) ((adj_iff n y z).mp h₃)
  · intro Y hY
    by_contra! hn
    let D (n : ℕ) : Set (X n) := {x | ∃ β ∈ Y, a β n = x}
    have hfirst (β : Vtx) (hβ : β ∈ Y) (n : ℕ) : a β n ∈ D n :=
      ⟨β, hβ, rfl⟩
    have hsecond (β : Vtx) (hβ : β ∈ Y) (n : ℕ) : b β n ∉ D n := by
      rintro ⟨γ, hγ, he⟩
      by_cases hh : β = γ
      · subst γ
        exact (hab β n).ne he
      · exact hn n β hβ γ hγ hh ((adj_iff n β γ).mpr (Or.inl he.symm))
    obtain ⟨i, N, hN⟩ := hcov D
    have hβ : ∃ β ∈ Y, index i < β := by
      by_contra! hh
      have hle : #Y ≤ #(Iic (index i)) := mk_le_mk_of_subset fun y hy => hh y hy
      have hlt : #(Iic (index i)) < ℵ_ (ω + 1) := by
        have h := mk_Iic_lt (index i) (by rw [mk_Vtx, type_toType])
          (by rw [mk_Vtx]; exact aleph0_le_aleph _)
        rwa [mk_Vtx] at h
      rw [hY] at hle
      exact (not_le_of_gt hlt) hle
    obtain ⟨β, hβY, hiβ⟩ := hβ
    let j : Earlier index β := ⟨i, hiβ⟩
    obtain ⟨m, hm⟩ := exists_lt_cut (earlierSlot index β j)
    let n := max N m
    have hj : earlierSlot index β j < cut n :=
      hm.trans_le (cut_strictMono.monotone (le_max_right N m))
    let k : Active index β n := ⟨j, hj⟩
    have hD : D n ∈ F k.1.1 n := hN n (le_max_left N m)
    exact hsecond β hβY n ((hs β n k (D n) hD).mp (hfirst β hβY n))

/-- Finite-gap sufficient condition: the powerset alphabets fit in the
top successor product, which can be localized by the exact identity. -/
theorem negative_of_finite_products (X : ℕ → Type)
    [∀ n, LinearOrder (X n)] (μ : ℕ → Cardinal.{0}) (d : ℕ)
    (hμ : ∀ n : ℕ, ℵ_ (n : Ordinal) ≤ μ n)
    (hX : ∀ n, (2 : Cardinal) ^ μ n < #(X n))
    (hsize : ∀ n, #(Set (X n)) ≤ up (μ n) d)
    (hdom : ∀ j : ℕ, j < d → HasDom (Alph μ (j+1)) (ℵ_ (ω + 1))) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  have hloc := (finite_successor_iff μ (ℵ_ (ω + 1))
    (fun n => (aleph0_le_aleph _).trans (hμ n)) (aleph0_le_aleph _) d).mpr hdom
  have he (n : ℕ) : #(Set (X n)) ≤ #(Alph μ d n) := by
    rw [mk_alph]
    exact hsize n
  apply negative_of_cut_localization X μ hμ hX
  exact restrict_loc μ (ℵ_ (ω + 1)) (fun n => ((Cardinal.le_def _ _).mp (he n)).some) hloc

end Erdos1168.CutSlalom

#print axioms Erdos1168.CutSlalom.negative_of_cut_localization
#print axioms Erdos1168.CutSlalom.negative_of_finite_products
