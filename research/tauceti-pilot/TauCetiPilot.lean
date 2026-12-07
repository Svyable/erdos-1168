module

public import TauCeti.SetTheory.Cardinal.AlephOne
public import TauCeti.SetTheory.Ordinal.Family
public import TauCeti.SetTheory.Ordinal.RankBounds

/-! A targeted import and axiom smoke test, not an assertion of a new
partition theorem. Only modules from the audited release are imported. -/

#check TauCeti.mk_le_aleph_one_mul_of_mk_preimage_le
#check TauCeti.mk_le_aleph_one_of_countable_preimage
#check TauCeti.countable_iff_exists_lt_omega_one_forall_lt
#check TauCeti.Ordinal.lift_iSup
#check TauCeti.boundedRankOn_sUnion_iff

#print axioms TauCeti.mk_le_aleph_one_mul_of_mk_preimage_le
#print axioms TauCeti.mk_le_aleph_one_of_countable_preimage
#print axioms TauCeti.countable_iff_exists_lt_omega_one_forall_lt
#print axioms TauCeti.Ordinal.lift_iSup
#print axioms TauCeti.boundedRankOn_sUnion_iff
