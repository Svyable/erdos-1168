module

public import Erdos1218.TriangleCharges
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A scalar finite test for the negative partition relation

Within one positive colour, each triangle is counted once at each
of its three edges. Test arbitrary finite edge sets, including all
crossing constraints. The same edge weights must work in all tests.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.EdgeBudgets

/-- Third vertices of triangles based at e, when e is an edge of F. -/
noncomputable def tips (F : Finset Edge) (e : Edge) : Finset Vtx := by
  classical
  exact (F.biUnion Sym2.toFinset).filter fun z =>
    z ∉ e ∧ ∀ x ∈ e, s(x,z) ∈ F

theorem mem_tips {F : Finset Edge} {x y z : Vtx} :
    z ∈ tips F s(x,y) ↔ x ≠ z ∧ y ≠ z ∧ s(x,z) ∈ F ∧ s(y,z) ∈ F := by
  classical
  unfold tips
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,out,h⟩
    exact ⟨fun e => out (Sym2.mem_iff.mpr (Or.inl e.symm)),
      fun e => out (Sym2.mem_iff.mpr (Or.inr e.symm)),
      h x (Sym2.mem_iff.mpr (Or.inl rfl)),h y (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · rintro ⟨hx,hy,a,b⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨_,a,Sym2.mem_toFinset.mpr
      (Sym2.mem_iff.mpr (Or.inr rfl))⟩,?_,?_⟩
    · exact fun h => (Sym2.mem_iff.mp h).elim (Ne.symm hx) (Ne.symm hy)
    · intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact a
      · exact b

noncomputable def mass (F : Finset Edge) : ℕ := ∑ e ∈ F, (tips F e).card

/-- Every minimal colouring failure overspends at *every* edge.
Summing, the deficit is at least the entire edge count. -/
theorem web_gap {F : Finset Edge} {w : Edge → ℕ} (h : Web w F) :
    (∑ e ∈ F, w e) + F.card ≤ mass F := by
  have pointwise (e : Edge) (he : e ∈ F) : w e + 1 ≤ (tips F e).card := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨z,hz⟩ := h.2 x y he
      let f (i : Fin (w s(x,y) + 1)) : tips F s(x,y) :=
        ⟨z i,mem_tips.mpr ⟨(hz i).1,(hz i).2.1,(hz i).2.2.1,(hz i).2.2.2.1⟩⟩
      have inj : Function.Injective f := fun _ _ eq => z.injective (congrArg Subtype.val eq)
      simpa using Fintype.card_le_of_injective f inj
  have le := Finset.sum_le_sum pointwise
  simpa [mass,Finset.sum_add_distrib] using le

/-- A single integer inequality per finite subgraph suffices. -/
theorem refine_of_mass {G : Set Edge} {w : Edge → ℕ}
    (bound : ∀ F : Finset Edge, (F : Set Edge) ⊆ G → mass F ≤ ∑ e ∈ F, w e) :
    Fits w G := by
  apply finite_to_global
  intro F sub
  by_contra bad
  obtain ⟨H,hh,hc⟩ := shrink _ _ bad
  have le := (web_gap hc.web).trans (bound H (fun _ h => sub (hh h)))
  exact (Nat.lt_add_of_pos_right (Finset.card_pos.mpr hc.nonempty)).not_ge le

/-- One colour, selected before all vertex deletions and all choices
of finite budgets, witnesses the failure of the scalar bound. -/
theorem forced_gap (g : Edge → ℕ) (hit : Hits g)
    (ram : CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ n : ℕ, ∀ D : Set Vtx, #D ≤ ℵ_ ω → ∀ w : Edge → ℕ,
      ∃ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D ∧ F.Nonempty ∧
        (∑ e ∈ F, w e) + F.card ≤ mass F := by
  obtain ⟨n,h⟩ := forced_critical g hit ram
  refine ⟨n,?_⟩
  intro D small w
  obtain ⟨F,sub,crit,web⟩ := h D small w
  exact ⟨F,sub,crit.nonempty,web_gap web⟩

theorem negative_iff_mass :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g : Edge → ℕ, Hits g ∧ ∀ n : ℕ, ∃ D : Set Vtx, #D ≤ ℵ_ ω ∧
        ∃ w : Edge → ℕ, ∀ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D →
          mass F ≤ ∑ e ∈ F, w e := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨g,hg⟩ := not_forall.mp hn
    refine ⟨g,fun A ha hz => hg (Or.inl ⟨A,hz,ha⟩),?_⟩
    intro n
    refine ⟨∅,by simp,fun _ => 0,?_⟩
    intro F sub
    apply Finset.sum_le_sum
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have empty : tips F s(x,y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hx,hy,a,b⟩ := mem_tips.mp hz
        have edge := sub he
        exact hg (Or.inr ⟨n,x,y,z,fun h => edge.2.1 (Sym2.mk_isDiag_iff.mpr h),
          hx,hy,edge.1,(sub a).1,(sub b).1⟩)
      rw [empty]
      exact le_rfl
  · rintro ⟨g,hit,h⟩
    choose D small w bound using h
    have fit (n : ℕ) := refine_of_mass (bound n)
    unfold Fits at fit
    choose b hb using fit
    exact assemble g hit D small b (fun n => (hb n).2)

/-- Sharp strict version. Equality already fails on one triangle. -/
theorem refine_of_strict {G : Set Edge} {w : Edge → ℕ}
    (bound : ∀ F : Finset Edge, (F : Set Edge) ⊆ G → F.Nonempty →
      mass F < (∑ e ∈ F, w e) + F.card) : Fits w G := by
  apply finite_to_global
  intro F sub
  by_contra bad
  obtain ⟨H,hh,hc⟩ := shrink _ _ bad
  exact (bound H (fun _ h => sub (hh h)) hc.nonempty).not_ge (web_gap hc.web)

/-- Even testing every subset with a non-strict bound is insufficient
for the specified budget. On a three-vertex host every edge has at most
one possible tip, yet budget zero forces a monochromatic triangle. -/
theorem strict_needed (x y z : Vtx) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ G : Set Edge, (∀ F : Finset Edge, (F : Set Edge) ⊆ G → mass F ≤ F.card) ∧
      ¬ Fits (fun _ => 0) G := by
  classical
  let S : Finset Vtx := {x,y,z}
  let G := {e : Edge | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S}
  have card : S.card = 3 := by simp [S,xy,xz,yz]
  have edge (u v : Vtx) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) : s(u,v) ∈ G := by
    refine ⟨fun h => ne (Sym2.mk_isDiag_iff.mp h),?_⟩
    intro t ht
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · exact hu
    · exact hv
  refine ⟨G,?_,?_⟩
  · intro F sub
    have one (e : Edge) (he : e ∈ F) : (tips F e).card ≤ 1 := by
      have hs : e.toFinset ⊆ S := fun t ht => (sub he).2 t (Sym2.mem_toFinset.mp ht)
      have inc : tips F e ⊆ S \ e.toFinset := by
        intro t ht
        unfold tips at ht
        obtain ⟨ht,out,_⟩ := Finset.mem_filter.mp ht
        obtain ⟨a,ha,hta⟩ := Finset.mem_biUnion.mp ht
        exact Finset.mem_sdiff.mpr ⟨(sub ha).2 t (Sym2.mem_toFinset.mp hta),
          fun h => out (Sym2.mem_toFinset.mp h)⟩
      refine (Finset.card_le_card inc).trans ?_
      simp only [Finset.card_sdiff_of_subset hs,card,Sym2.card_toFinset_of_not_isDiag e (sub he).1]
      decide
    simpa [mass] using Finset.sum_le_sum one
  · rintro ⟨b,hb,safe⟩
    have a := edge x y (by simp [S]) (by simp [S]) xy
    have d := edge x z (by simp [S]) (by simp [S]) xz
    have f := edge y z (by simp [S]) (by simp [S]) yz
    have zero (e : Edge) (he : e ∈ G) := Nat.eq_zero_of_le_zero (hb e he)
    exact safe x y z xy xz yz a d f ((zero _ a).trans (zero _ d).symm)
      ((zero _ a).trans (zero _ f).symm)

end Erdos1168.EdgeBudgets

#print axioms Erdos1168.EdgeBudgets.web_gap
#print axioms Erdos1168.EdgeBudgets.refine_of_mass
#print axioms Erdos1168.EdgeBudgets.forced_gap
#print axioms Erdos1168.EdgeBudgets.negative_iff_mass
#print axioms Erdos1168.EdgeBudgets.refine_of_strict
#print axioms Erdos1168.EdgeBudgets.strict_needed
