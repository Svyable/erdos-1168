module

public import Erdos1218.EHR1168

/-! # Erdős 1168: proof matching the independently stated Challenge. -/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1168.erdos_1168.variants

/-- The classical negative partition relation of Erdős, Hajnal and Rado
under the generalized continuum hypothesis. The ZFC problem remains open. -/
theorem under_GCH (hGCH : GCH) : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) :=
  Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH hGCH

end Erdos1168.erdos_1168.variants

#print axioms Erdos1168.erdos_1168.variants.under_GCH
