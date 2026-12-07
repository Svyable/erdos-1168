module

public import TauCeti.SetTheory.Forcing.Distributive
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.PName
public import TauCeti.SetTheory.Cardinal.Partition.ErdosRado
public import TauCeti.SetTheory.Cardinal.Partition.Pigeonhole

/-!
# Downstream dependency probe
An isolated experiment, not imported by the existing Erdős 1168 library.
The two theorems test a useful full-support product closure step.
No assertion about generic extensions or the partition problem is made.
-/

public section

open TauCeti.Forcing
universe u v

namespace Erdos1168TauCetiProbe

theorem full_product_countablyClosed {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (h : ∀ i, IsCountablyClosed (P i)) :
    IsCountablyClosed (∀ i, P i) := by
  classical
  apply isCountablyClosed_iff.mpr
  intro f hf
  have hb (i : I) : ∃ q : P i, ∀ n : ℕ, q ≤ f n i :=
    isCountablyClosed_iff.mp (h i) (fun n => f n i)
      (fun _ _ hmn => hf hmn i)
  choose q hq using hb
  exact ⟨q, fun n i => hq i n⟩

theorem full_product_countablyDistributive {I : Type u} (P : I → Type v)
    [∀ i, Preorder (P i)] (h : ∀ i, IsCountablyClosed (P i)) :
    IsCountablyDistributive (∀ i, P i) :=
  (full_product_countablyClosed P h).isCountablyDistributive

end Erdos1168TauCetiProbe

#check TauCeti.Forcing.IsLtClosed.isLtDistributive
#check TauCeti.Forcing.IsKnaster
#check TauCeti.Forcing.PName.val
#check Cardinal.erdos_rado
#check TauCeti.infinite_pigeonhole_set_lift

#print axioms Erdos1168TauCetiProbe.full_product_countablyClosed
#print axioms Erdos1168TauCetiProbe.full_product_countablyDistributive
