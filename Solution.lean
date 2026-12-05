module

public import Erdos1218.EHR1168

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

end erdos_1168.variants

end Erdos1168

#print axioms Erdos1168.erdos_1168.variants.under_GCH
