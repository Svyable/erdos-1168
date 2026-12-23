module

public import Erdos1218.LargeFiberReduction

/-! # Extracting a witness from sparse triangle links

The input may have positive monochromatic triangles. Test only one endpoint
per bounded initial segment, allowing an endpoint-dependent vertex cover.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Erdos1168.RainbowClique

namespace Erdos1168.TrianglePools

variable {V : Type} (c : Sym2 V → ℕ)

/-- The link of y contains an edge with both ends in S. -/
def Closes (S : Set V) (y : V) : Prop :=
  ∃ x ∈ S, ∃ z ∈ S, ∃ n : ℕ, x ≠ z ∧ x ≠ y ∧ z ≠ y ∧
    c s(x,z) = n+1 ∧ c s(x,y) = n+1 ∧ c s(z,y) = n+1

def FreeOn (S : Set V) : Prop := ∀ y ∈ S, ¬ Closes c S y

theorem maximal_free (A : Set V) :
    ∃ M ⊆ A, FreeOn c M ∧ ∀ y ∈ A, y ∉ M → Closes c M y := by
  classical
  let P : Set (Set V) := {S | S ⊆ A ∧ FreeOn c S}
  obtain ⟨M,hM⟩ := zorn_subset P (by
    intro C hC chain
    have joint (S T : Set V) (hs : S ∈ C) (ht : T ∈ C) :
        ∃ U ∈ C, S ⊆ U ∧ T ⊆ U := by
      rcases eq_or_ne S T with rfl | hn
      · exact ⟨S,hs,subset_rfl,subset_rfl⟩
      rcases chain hs ht hn with h | h
      · exact ⟨T,ht,h,subset_rfl⟩
      · exact ⟨S,hs,subset_rfl,h⟩
    refine ⟨⋃₀ C, ⟨?_,?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
    · rintro x ⟨S,hs,hx⟩
      exact (hC hs).1 hx
    · rintro y ⟨S,hs,hy⟩ ⟨x,⟨T,ht,hx⟩,z,⟨U,hu,hz⟩,h⟩
      obtain ⟨W,hw,htw,huw⟩ := joint T U ht hu
      obtain ⟨R,hr,hsr,hwr⟩ := joint S W hs hw
      exact (hC hr).2 y (hsr hy) ⟨x,hwr (htw hx),z,hwr (huw hz),h⟩)
  have hm : M ⊆ A ∧ FreeOn c M := hM.prop
  refine ⟨M,hm.1,hm.2,?_⟩
  intro y hy hout
  by_contra bad
  have hi : insert y M ∈ P := by
    refine ⟨insert_subset hy hm.1,?_⟩
    rintro w hw ⟨x,hx,z,hz,n,hxz,hxw,hzw,a,b,d⟩
    rcases hw with rfl | hw
    · exact bad ⟨x,hx.resolve_left hxw,z,hz.resolve_left hzw,n,hxz,hxw,hzw,a,b,d⟩
    rcases hx with rfl | hx
    · rw [Sym2.eq_swap] at a b
      exact bad ⟨z,hz.resolve_left hxz.symm,w,hw,n,hzw,hxz.symm,hxw.symm,d,a,b⟩
    rcases hz with rfl | hz
    · rw [Sym2.eq_swap] at d
      exact bad ⟨x,hx,w,hw,n,hxw,hxz,hzw.symm,b,a,d⟩
    exact hm.2 w hw ⟨x,hx,z,hz,n,hxz,hxw,hzw,a,b,d⟩
  exact hout ((hM.eq_of_subset hi (subset_insert y M)).symm ▸ mem_insert y M)

/-- Either extract a large free set or trap every outsider with a link
that survives every deletion of fewer than μ vertices. -/
theorem extraction {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (A : Set V) :
    (∃ S ⊆ A, μ < #S ∧ FreeOn c S) ∨
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D →
      ∀ E : Set V, #E < μ → Closes c (D \ E) y := by
  classical
  by_cases h : ∃ S ⊆ A, μ < #S ∧ FreeOn c S
  · exact Or.inl h
  right
  apply amplify_pools hμ A (Closes c)
  · rintro S T y hst ⟨x,hx,z,hz,q⟩
    exact ⟨x,hst hx,z,hst hz,q⟩
  · intro R hr
    obtain ⟨M,hm,hf,hc⟩ := maximal_free c R
    exact ⟨M,hm,le_of_not_gt (fun ht => h ⟨M,hm.trans hr,ht,hf⟩),hc⟩

/-- Only one trial beyond each cut is needed. The gap between the cut and
the trial vertex is unconstrained. -/
def SparseLinks (g : Sym2 Vtx → ℕ) : Prop :=
  ∀ a : Vtx, ∃ y : Vtx, a < y ∧ ∃ E : Set Vtx, #E < ℵ_ ω ∧
    ¬ Closes g (Iic a \ E) y

theorem extract_full (g : Sym2 Vtx → ℕ) (hs : SparseLinks g) :
    ∃ S : Set Vtx, #S = ℵ_ (ω + 1) ∧ FreeOn g S := by
  rcases extraction g (aleph0_le_aleph ω) univ with
    ⟨S,_,hb,hf⟩ | ⟨D,_,hd,ht⟩
  · exact ⟨S,le_antisymm ((mk_set_le S).trans mk_Vtx.le)
      (succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr hb)),hf⟩
  have bounded : ∃ a : Vtx, D ⊆ Iic a := by
    by_contra! hn
    have cof : IsCofinal D := fun a => by
      obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp (hn a)
      exact ⟨x,hx,(lt_of_not_ge hxa).le⟩
    have h := (Order.cof_le cof).trans hd
    rw [Ordinal.cof_toType, ← succ_aleph_omega, (isRegular_succ (aleph0_le_aleph ω)).cof_ord] at h
    exact (Order.lt_succ _).not_ge h
  obtain ⟨a,ha⟩ := bounded
  obtain ⟨y,hy,E,he,hf⟩ := hs a
  obtain ⟨x,hx,z,hz,h⟩ := ht y (mem_univ _) (fun h => hy.not_ge (ha h)) E he
  exact (hf ⟨x,⟨ha hx.1,hx.2⟩,z,⟨ha hz.1,hz.2⟩,h⟩).elim

/-- Exact negative direction of #1168 with a locally repairable input. -/
theorem negative_iff_sparse_links :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g : Sym2 Vtx → ℕ, (∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B) ∧
        SparseLinks g := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨g,hg⟩ := not_forall.mp hn
    refine ⟨g,fun B hb hz => hg (Or.inl ⟨B,hz,hb⟩),?_⟩
    intro a
    have later : ∃ y : Vtx, a < y := by
      by_contra! h
      have hl := mk_le_mk_of_subset (show (univ : Set Vtx) ⊆ Iic a from fun y _ => h y)
      rw [mk_univ] at hl
      exact (mk_Iic_lt a (by rw [mk_Vtx, type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)).not_ge hl
    obtain ⟨y,hy⟩ := later
    refine ⟨y,hy,∅,by simpa using (aleph0_pos.trans_le (aleph0_le_aleph ω)),?_⟩
    rintro ⟨x,_,z,_,n,h⟩
    exact hg (Or.inr ⟨n,x,z,y,h⟩)
  · rintro ⟨g,hit,hs⟩ ram
    obtain ⟨S,hS,hf⟩ := extract_full g hs
    obtain ⟨e⟩ := (Cardinal.le_def Vtx S).mp (mk_Vtx.trans hS.symm).le
    let f : Vtx → Vtx := fun x => (e x).val
    have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
    rcases ram (fun p => g (Sym2.map f p)) with
      ⟨B,hz,hB⟩ | ⟨n,x,z,y,hxz,hxy,hzy,a,b,d⟩
    · apply hit (f '' B) ((mk_image_eq inj).trans hB)
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
      exact hz x hx y hy (fun h => hne (congrArg f h))
    · exact hf (f y) (e y).property ⟨f x,(e x).property,f z,(e z).property,n,
        inj.ne hxz,inj.ne hxy,inj.ne hzy,a,b,d⟩

/-- At the non-strict threshold every cut can be erased. Even a host
hitting every full set can then have no infinite free restriction. -/
theorem sharp_threshold :
    ∃ g : Sym2 Vtx → ℕ,
      (∀ B : Set Vtx, #B = ℵ_ (ω + 1) → ¬ ZeroOn g B) ∧
      (∀ a : Vtx, ∃ y : Vtx, a < y ∧ ∃ E : Set Vtx, #E ≤ ℵ_ ω ∧
        ¬ Closes g (Iic a \ E) y) ∧
      ∀ S : Set Vtx, S.Infinite → ¬ FreeOn g S := by
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · intro B hb hz
    have hi : B.Infinite := Set.infinite_coe_iff.mp
      (aleph0_le_mk_iff.mp ((aleph0_le_aleph _).trans hb.ge))
    obtain ⟨x,hx⟩ := hi.nonempty
    obtain ⟨y,hy,h⟩ := hi.exists_notMem_finite (finite_singleton x)
    exact Nat.one_ne_zero (hz y hy x hx (fun e => h e))
  · intro a
    have hl := mk_Iic_lt a (by rw [mk_Vtx, type_toType])
      (by rw [mk_Vtx]; exact aleph0_le_aleph _)
    have later : ∃ y : Vtx, a < y := by
      by_contra! h
      exact hl.not_ge (mk_univ.ge.trans
        (mk_le_mk_of_subset (show (univ : Set Vtx) ⊆ Iic a from fun y _ => h y)))
    obtain ⟨y,hy⟩ := later
    have bound := hl.trans_le (mk_Vtx.le.trans succ_aleph_omega.ge)
    refine ⟨y,hy,Iic a,Order.lt_succ_iff.mp bound,?_⟩
    rintro ⟨_,hx,_⟩
    exact hx.2 hx.1
  · intro S hi hf
    obtain ⟨x,hx⟩ := hi.nonempty
    obtain ⟨z,hz,h⟩ := hi.exists_notMem_finite (finite_singleton x)
    obtain ⟨y,hy,k⟩ := hi.exists_notMem_finite ((finite_singleton x).insert z)
    exact hf y hy ⟨x,hx,z,hz,0,fun e => h e.symm,fun e => k (Or.inr e.symm),
      fun e => k (Or.inl e.symm),rfl,rfl,rfl⟩

end Erdos1168.TrianglePools

#print axioms Erdos1168.TrianglePools.extraction
#print axioms Erdos1168.TrianglePools.extract_full
#print axioms Erdos1168.TrianglePools.negative_iff_sparse_links
#print axioms Erdos1168.TrianglePools.sharp_threshold
