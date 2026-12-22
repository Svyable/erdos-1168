module

public import Erdos1218.FirstDifferenceWiring

/-!
# Pulling pair colourings back along a cofinal projection

Every full set projects onto a set of full cofinality. Pairs collapsing
to one point must receive zero, regardless of the original diagonal.
This gives an exact threshold for binary meet witnesses in the sense
of FirstDifferenceWiring, strengthened to require distinct branches.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.FirstDifference

universe u

theorem full_projection {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ f : κ.ord.ToType → κ.ord.cof.ord.ToType,
      ∀ A : Set κ.ord.ToType, #A = κ → #(f '' A) = κ.ord.cof := by
  classical
  obtain ⟨T, ht, hT⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hT
  obtain ⟨e⟩ := Cardinal.eq.mp (hT.trans (mk_ord_toType κ.ord.cof).symm)
  choose t hmem hle using fun x => ht x
  let f (x : κ.ord.ToType) := e ⟨t x, hmem x⟩
  refine ⟨f, fun A hA => le_antisymm ((mk_set_le _).trans (mk_ord_toType _).le) ?_⟩
  have hc : IsCofinal (t '' A) := by
    intro b
    by_contra hn
    have hs : A ⊆ Iic b := by
      intro x hx
      exact le_of_not_gt fun h => hn ⟨t x, ⟨x, hx, rfl⟩, h.le.trans (hle x)⟩
    have hlt := mk_Iic_lt b (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hκ)
    rw [mk_ord_toType] at hlt
    exact hlt.not_ge (hA.ge.trans (mk_le_mk_of_subset hs))
  have hb := Order.cof_le hc
  rw [Ordinal.cof_toType] at hb
  let g (i : κ.ord.cof.ord.ToType) := (e.symm i).val
  have he : t '' A ⊆ g '' (f '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, by simp [g, f]⟩
  exact hb.trans ((mk_le_mk_of_subset he).trans mk_image_le)

/-- The source colouring may be arbitrary on the diagonal. -/
theorem negative_of_negative_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ¬ CardinalCountableColorRamsey κ.ord.cof) :
    ¬ CardinalCountableColorRamsey κ := by
  classical
  obtain ⟨f, hf⟩ := full_projection hκ
  intro hr
  apply h
  intro c
  let d (x y : κ.ord.ToType) := if f x = f y then 0 else c s(f x, f y)
  have symm (x y) : d x y = d y x := by
    unfold d
    by_cases he : f x = f y
    · simp [he]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he), Sym2.eq_swap]
  have pos {x y n} (hp : d x y = n + 1) :
      f x ≠ f y ∧ c s(f x, f y) = n + 1 := by
    unfold d at hp
    split at hp
    · exact (Nat.succ_ne_zero n hp.symm).elim
    · exact ⟨by assumption, hp⟩
  rcases hr (Sym2.lift ⟨d, symm⟩) with ⟨A, ha, hs⟩ | ⟨n,x,y,z,_,_,_,p,q,r⟩
  · refine Or.inl ⟨f '' A, ?_, hf A hs⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    have hz : d x y = 0 := ha x hx y hy (fun he => hne (congrArg f he))
    exact (ite_eq_right hne).symm.trans hz
  · exact Or.inr ⟨n, f x, f y, f z, (pos p).1, (pos q).1, (pos r).1,
      (pos p).2, (pos q).2, (pos r).2⟩

/-- We require distinct branches, even at singular cardinals. -/
def DistinctMeetWitness (κ : Cardinal.{0}) : Prop :=
  ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J)
    (x : κ.ord.ToType → J → Bool) (h : J × (J → Option Bool) → ℕ)
    (c : Sym2 κ.ord.ToType → ℕ),
    Function.Injective x ∧ (∀ a b, c s(a,b) = mcol x h a b) ∧ ¬ RamseyAlternative c

private theorem first_split {V J : Type} [LinearOrder J] [WellFoundedLT J]
    (x : V → J → Bool) (hx : Function.Injective x) {a b : V} (hab : a ≠ b) :
    ∃ i, (∀ j < i, x a j = x b j) ∧ x a i ≠ x b i := by
  classical
  have he : ∃ i, x a i ≠ x b i := by
    by_contra! hn
    exact hab (hx (funext hn))
  exact ⟨wellFounded_lt.min {i | x a i ≠ x b i} he,
    fun _ hj => by
      by_contra hne
      exact wellFounded_lt.not_lt_min {i | x a i ≠ x b i} hne hj,
    wellFounded_lt.min_mem _ he⟩

theorem distinct_meet_iff {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) :
    DistinctMeetWitness κ ↔ κ.ord.cof ≤ 2 ^ ℵ₀ := by
  classical
  constructor
  · rintro ⟨J, lo, wf, x, h, c, _, hc, hn⟩
    exact le_of_not_gt fun ht => hn (ramseyAlternative_of_isMeetColoring J κ hκ ht c
      ⟨x, h, fun a b _ => hc a b⟩)
  intro hcont
  obtain ⟨f, hf⟩ := full_projection hκ
  obtain ⟨r⟩ := (Cardinal.le_def κ.ord.cof.ord.ToType (ℕ → Bool)).mp (by
    simpa only [mk_ord_toType, mk_arrow, mk_nat, mk_bool, Cardinal.lift_id] using hcont)
  let V := κ.ord.ToType
  let J := ℕ ⊕ₗ V
  let wf : WellFoundedLT J :=
    Sum.lex_wf (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := V))
  let x (a : V) (j : J) := Sum.elim (r (f a)) (fun b => decide (a = b)) (ofLex j)
  let h (p : J × (J → Option Bool)) := Sum.elim Nat.succ (fun _ => 0) (ofLex p.1)
  have hx : Function.Injective x := by
    intro a b he
    have hh := congrFun he (toLex (Sum.inr b))
    change decide (a = b) = decide (b = b) at hh
    simpa using hh
  have hs (a b : V) : mcol x h a b = mcol x h b a := by
    by_cases he : a = b
    · rw [he]
    obtain ⟨i, hl, hi⟩ := first_split x hx he
    rw [mcol_eq x h hl hi, mcol_eq x h (fun j hj => (hl j hj).symm) hi.symm]
    rfl
  let c : Sym2 V → ℕ := Sym2.lift ⟨mcol x h, hs⟩
  have pos {a b : V} {n : ℕ} (hab : a ≠ b) (hp : c s(a,b) = n + 1) :
      r (f a) n ≠ r (f b) n := by
    obtain ⟨i, hl, hi⟩ := first_split x hx hab
    change mcol x h a b = n + 1 at hp
    rw [mcol_eq x h hl hi] at hp
    induction i using Lex.rec with
    | _ i =>
      cases i with
      | inl m =>
        have hm : m = n := Nat.succ.inj hp
        subst n
        exact hi
      | inr _ => exact (Nat.succ_ne_zero n hp.symm).elim
  refine ⟨J, inferInstance, wf, x, h, c, hx, fun _ _ => rfl, ?_⟩
  rintro (⟨A, ha, hcard⟩ | ⟨n,a,b,d,hab,had,hbd,p,q,s⟩)
  · have hlarge : 1 < #(f '' A) := by
      rw [hf A hcard]
      exact one_lt_cof_iff.mpr (isSuccLimit_ord hκ)
    let := one_lt_iff_nontrivial.mp hlarge
    obtain ⟨⟨_,a,ha',rfl⟩, ⟨_,b,hb',rfl⟩, hne⟩ := exists_pair_ne (↥(f '' A))
    have hfab : f a ≠ f b := fun he => hne (Subtype.ext he)
    have hab : a ≠ b := fun he => hfab (congrArg f he)
    have hz : mcol x h a b = 0 := ha a ha' b hb' hab
    obtain ⟨i, hl, hi⟩ := first_split x hx hab
    rw [mcol_eq x h hl hi] at hz
    induction i using Lex.rec with
    | _ i =>
      cases i with
      | inl m => exact Nat.succ_ne_zero m hz
      | inr v => exact hfab (r.injective (funext fun j =>
          hl (toLex (Sum.inl j)) (Sum.Lex.inl_lt_inr j v)))
  · have p' := pos hab p
    have q' := pos had q
    have s' := pos hbd s
    cases ea : r (f a) n <;> cases eb : r (f b) n <;> cases ed : r (f d) n <;>
      simp_all only [ne_eq, not_true_eq_false]

theorem negative_of_cof_le_continuum {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (hc : κ.ord.cof ≤ 2 ^ ℵ₀) : ¬ CardinalCountableColorRamsey κ := by
  obtain ⟨_, _, _, _, _, c, _, _, hn⟩ := (distinct_meet_iff hκ).mpr hc
  exact fun hr => hn (hr c)

theorem distinct_meet_1168_iff :
    DistinctMeetWitness (ℵ_ (ω + 1)) ↔ (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 2 ^ ℵ₀ := by
  have hr : (ℵ_ (ω + 1) : Cardinal.{0}).IsRegular := isRegular_aleph_add_one ω
  rw [distinct_meet_iff hr.aleph0_le, hr.cof_ord]

end Erdos1168.FirstDifference

#print axioms Erdos1168.FirstDifference.full_projection
#print axioms Erdos1168.FirstDifference.negative_of_negative_cof
#print axioms Erdos1168.FirstDifference.distinct_meet_iff
#print axioms Erdos1168.FirstDifference.negative_of_cof_le_continuum
#print axioms Erdos1168.FirstDifference.distinct_meet_1168_iff
