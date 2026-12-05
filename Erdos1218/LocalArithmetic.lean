module

public import Erdos1218.EHR1168

/-!
# Local cardinal arithmetic for the Erdős 1168 construction

Candidate refinement of the supplied classical proof: the construction only
uses GCH to enumerate the aleph-omega-sized subsets. Isolate that input
and the sufficient local power equality. No claim of novelty or removal
of all cardinal-arithmetic hypotheses is made.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.EHR

/-- The coloring works whenever the requirements admit the needed enumeration. -/
theorem not_cardinalCountableColorRamsey_of_req_le (hreq : #Req ≤ #Vtx) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨index⟩ := (Cardinal.le_def Req Vtx).mp hreq
  intro h
  obtain ⟨X, hX, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h (colouring index)
  · obtain ⟨x, hx, y, hy, hne, hpos⟩ := exists_positive index X hcard
    exact (Nat.ne_of_gt hpos) (hX x hx y hy hne)
  · exact no_triangle index n x y z hxy hxz hyz h₁ h₂ h₃

/-- GCH at aleph omega alone supplies the enumeration. -/
theorem mk_Req_le_of_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) : #Req ≤ #Vtx := by
  have h1 : #Req ≤ #{t : Set Vtx // #t ≤ ℵ_ ω} := mk_subtype_mono fun t ht => ht.le
  refine h1.trans ((mk_bounded_set_le Vtx _).trans ?_)
  have hinf : ℵ₀ ≤ #Vtx := by rw [mk_Vtx]; exact aleph0_le_aleph _
  rw [max_eq_left hinf, mk_Vtx, ← hpow, ← power_mul, mul_eq_self (aleph0_le_aleph _)]

/-- The negative relation from the single local power equality, not global GCH. -/
theorem not_cardinalCountableColorRamsey_of_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) :=
  not_cardinalCountableColorRamsey_of_req_le (mk_Req_le_of_power_eq hpow)

end Erdos1218.EHR

#print axioms Erdos1218.EHR.not_cardinalCountableColorRamsey_of_req_le
#print axioms Erdos1218.EHR.not_cardinalCountableColorRamsey_of_power_eq
