module

public import Erdos1218.EHR1168
public import Erdos1218.LocalArithmetic
public import Erdos1218.Stick
public import Erdos1218.LargeContinuum
public import Erdos1218.TransversalThreshold
public import Erdos1218.OrderedTransversalThreshold
public import Erdos1218.FiniteLocalization
public import Erdos1218.ForwardTransversalReduction
public import Erdos1218.BackwardParallelTransversals
public import Erdos1218.BackwardExactThreshold
public import Erdos1218.AsymmetricTransversalThreshold
public import Erdos1218.PackedTransversalThreshold
public import Erdos1218.TransversalFactorization

/-! # Erdős 1168: proof matching the independently stated Challenge.

The original bundle proves the result in universe zero. The upstream declaration
is universe-polymorphic. The transport below uses the cardinal-lift equivalence
and the idea of transporting a coloring along an equivalence, as in Ian Qvist's
prior formalization (https://github.com/lefttosolve2/open-math-agents/pull/3357).
-/

@[expose] public section

open Cardinal Ordinal Set

universe v

namespace Erdos1168

/-- A partition relation on a lifted cardinal implies the relation on the original
cardinal, by transporting colorings and monochromatic witnesses. -/
theorem ramsey_of_lift {κ : Cardinal.{0}}
    (h : CardinalCountableColorRamsey (Cardinal.lift.{v} κ)) :
    CardinalCountableColorRamsey κ := by
  let K := Cardinal.lift.{v} κ
  have hsize : Cardinal.lift.{0} #(K.ord.ToType) =
      Cardinal.lift.{v} #(κ.ord.ToType) := by
    simp only [Cardinal.mk_ord_toType, Cardinal.lift_uzero, K]
  let e : K.ord.ToType ≃ κ.ord.ToType := (Cardinal.lift_mk_eq'.mp hsize).some
  intro c
  obtain ⟨A, hmono, hA⟩ | ⟨n, a, b, d, hab, had, hbd, h₁, h₂, h₃⟩ :=
    h (fun p => c (Sym2.map e p))
  · left
    refine ⟨e '' A, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hmono a ha b hb (fun eq => hxy (congrArg e eq))
    · have himage := Cardinal.mk_image_eq_lift e A e.injective
      have hlift : Cardinal.lift.{v} #(e '' A) = Cardinal.lift.{v} κ := by
        simpa only [hA, Cardinal.lift_uzero, K] using himage
      exact Cardinal.lift_injective hlift
  · right
    refine ⟨n, e a, e b, e d, ?_, ?_, ?_, h₁, h₂, h₃⟩
    · exact fun eq => hab (e.injective eq)
    · exact fun eq => had (e.injective eq)
    · exact fun eq => hbd (e.injective eq)

/-- Stick at the singular cardinal aleph omega: a small family of aleph-omega
subsets of the successor, with a member contained in every full-size subset. -/
def StickAtAlephOmega : Prop :=
  ∃ F : Set {S : Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType // #S = ℵ_ ω},
    #F ≤ #((ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType) ∧
      ∀ X : Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType,
        #X = ℵ_ (ω + 1) → ∃ S : F, S.1.1 ⊆ X

namespace erdos_1168.variants

/-- The classical negative partition relation of Erdős, Hajnal and Rado
under the generalized continuum hypothesis. The ZFC problem remains open. -/
theorem under_GCH (hGCH : GCH) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  have h0 : ¬ CardinalCountableColorRamsey (Order.succ (ℵ_ ω : Cardinal.{0})) := by
    rw [succ_aleph]
    exact Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH hGCH
  have hLift : ¬ CardinalCountableColorRamsey
      (Cardinal.lift.{v} (Order.succ (ℵ_ ω : Cardinal.{0}))) :=
    fun h => h0 (ramsey_of_lift h)
  rw [← succ_aleph]
  simpa only [Cardinal.lift_succ, Cardinal.lift_aleph, Ordinal.lift_omega0] using hLift

/-- The classical negative partition relation assuming the local power equality. -/
theorem under_local_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  have h0 : ¬ CardinalCountableColorRamsey (Order.succ (ℵ_ ω : Cardinal.{0})) := by
    rw [succ_aleph]
    exact Erdos1218.EHR.not_cardinalCountableColorRamsey_of_power_eq hpow
  have hLift : ¬ CardinalCountableColorRamsey
      (Cardinal.lift.{v} (Order.succ (ℵ_ ω : Cardinal.{0}))) :=
    fun h => h0 (ramsey_of_lift h)
  rw [← succ_aleph]
  simpa only [Cardinal.lift_succ, Cardinal.lift_aleph, Ordinal.lift_omega0] using hLift

/-- Garti–Hayut–Shelah, Theorem 3.3, specialized to aleph omega. -/
theorem under_stick (hstick : StickAtAlephOmega) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  have h0 : ¬ CardinalCountableColorRamsey (Order.succ (ℵ_ ω : Cardinal.{0})) := by
    rw [succ_aleph]
    exact Erdos1168.Stick.negative_of_stick hstick
  have hLift : ¬ CardinalCountableColorRamsey
      (Cardinal.lift.{v} (Order.succ (ℵ_ ω : Cardinal.{0}))) :=
    fun h => h0 (ramsey_of_lift h)
  rw [← succ_aleph]
  simpa only [Cardinal.lift_succ, Cardinal.lift_aleph, Ordinal.lift_omega0] using hLift

/-- The classical large-continuum case: if `ℵ_(ω+1) ≤ 2 ^ ℵ₀` the negative relation
holds in ZFC (Garti–Hayut–Shelah, arXiv:2502.16625v2, introduction). -/
theorem under_large_continuum (hc : ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) :=
  Erdos1168.LargeContinuum.negative_of_le_continuum hc

/-- The negative relation under stick at `ℵ_ω` or a large continuum. -/
theorem under_stick_or_large_continuum
    (h : StickAtAlephOmega ∨ ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) :=
  h.elim under_stick under_large_continuum

end erdos_1168.variants

end Erdos1168

#print axioms Erdos1168.erdos_1168.variants.under_GCH

#print axioms Erdos1168.erdos_1168.variants.under_local_power_eq
#print axioms Erdos1168.erdos_1168.variants.under_stick
#print axioms Erdos1168.erdos_1168.variants.under_large_continuum
#print axioms Erdos1168.erdos_1168.variants.under_stick_or_large_continuum
