module

public import Erdos1218.BinarySaturation
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Keeping the missing pattern while preserving hits

Each demand is a full set with a finite menu of labelled edges.
Choices and cuts can be rebuilt from scratch on each finite test.
A single simultaneous limit preserves one choice per menu and all
required separations. The missing pattern is normalised to all false.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Filter
namespace Erdos1168.PatternCompactness

abbrev Full := {A : Set Vtx // #A = ℵ_ (ω + 1)}
abbrev Code := Vtx → Vtx → ℕ → Bool
abbrev Test := Vtx → Vtx → Vtx → Prop

structure Ticket where
  x : Vtx
  y : Vtx
  m : ℕ

def Valid (A : Full) (e : Ticket) : Prop :=
  e.x ∈ A.val ∧ e.y ∈ A.val ∧ e.x < e.y

/-- The endpoint y sees a true bit at m. All later tests comparing
this pair must separate it at that same bit. -/
def Works (R : Test) (C : Code) (Z : Set Vtx) (e : Ticket) : Prop :=
  C e.y e.x e.m = true ∧
    ∀ z ∈ Z, e.y < z → R e.x e.y z → C z e.x e.m ≠ C z e.y e.m

def FiniteTests (R : Test) (W : Full → Set Ticket) : Prop :=
  ∀ F : Finset Full, ∀ Z : Finset Vtx, ∃ C : Code,
    ∀ A ∈ F, ∃ e ∈ W A, Works R C Z e

def Menus (R : Test) (ok : Ticket → Prop) : Prop :=
  ∃ W : Full → Set Ticket, (∀ A, (W A).Finite) ∧
    (∀ A, ∀ e ∈ W A, Valid A e ∧ ok e) ∧ FiniteTests R W

def Persistent (R : Test) (ok : Ticket → Prop) : Prop :=
  ∃ C : Code, ∀ A : Full, ∃ e, Valid A e ∧ ok e ∧ Works R C univ e

private theorem bit_limit {I X : Type} (U : Ultrafilter I) (a : I → X → Bool) :
    ∃ b : X → Bool, ∀ x, ∀ᶠ i : I in U, a i x = b x := by
  have one (x : X) : ∃ v : Bool, ∀ᶠ i : I in U, a i x = v := by
    apply (Ultrafilter.eventually_exists_iff (f := U)).mp
    exact Eventually.of_forall fun i => ⟨a i x,rfl⟩
  exact Classical.skolem.mp one

/-- Neither labels nor binary codes need to be coherent across tests. -/
theorem compact (R : Test) (W : Full → Set Ticket)
    (finite : ∀ A, (W A).Finite) (h : FiniteTests R W) :
    ∃ C : Code, ∀ A, ∃ e ∈ W A, Works R C univ e := by
  classical
  let I := Finset Full × Finset Vtx
  let U : Ultrafilter I := Ultrafilter.of atTop
  choose c hc using h
  let a (i : I) (t : Vtx × Vtx × ℕ) := c i.1 i.2 t.1 t.2.1 t.2.2
  obtain ⟨b,hb⟩ := bit_limit U a
  let C : Code := fun y x m => b (y,x,m)
  have stable (y x : Vtx) (m : ℕ) : ∀ᶠ i : I in U, c i.1 i.2 y x m = C y x m :=
    hb (y,x,m)
  have beyond (t : I) : ∀ᶠ i : I in U, t ≤ i :=
    (eventually_ge_atTop t).filter_mono (Ultrafilter.of_le _)
  refine ⟨C,?_⟩
  intro A
  have avail : ∀ᶠ i : I in U, ∃ e ∈ W A, Works R (c i.1 i.2) i.2 e :=
    (beyond ({A},∅)).mono fun i hi => hc i.1 i.2 A (hi.1 (Finset.mem_singleton_self _))
  obtain ⟨e,he,good⟩ := (Ultrafilter.eventually_exists_mem_iff (finite A)).mp avail
  refine ⟨e,he,?_,?_⟩
  · obtain ⟨_,hg,eq⟩ := (good.and (stable e.y e.x e.m)).exists
    exact eq.symm.trans hg.1
  · intro z _ hz hr
    obtain ⟨i,hg,hi,hx,hy⟩ := (good.and ((beyond (∅,{z})).and
      ((stable z e.x e.m).and (stable z e.y e.m)))).exists
    rw [← hx,← hy]
    exact hg.2 z (hi.2 (Finset.mem_singleton_self _)) hz hr

theorem menus_iff_persistent (R : Test) (ok : Ticket → Prop) :
    Menus R ok ↔ Persistent R ok := by
  constructor
  · rintro ⟨W,fin,valid,h⟩
    obtain ⟨C,hC⟩ := compact R W fin h
    refine ⟨C,?_⟩
    intro A
    obtain ⟨e,he,hw⟩ := hC A
    exact ⟨e,(valid A e he).1,(valid A e he).2,hw⟩
  · rintro ⟨C,h⟩
    choose e valid ho hw using h
    refine ⟨fun A => {e A},fun _ => finite_singleton _,?_,?_⟩
    · rintro A _ rfl
      exact ⟨valid A,ho A⟩
    · exact fun _ _ => ⟨C,fun A _ => ⟨e A,rfl,(hw A).1,
        fun z _ => (hw A).2 z (mem_univ _)⟩⟩

def Whole : Test := fun _ _ _ => True

private theorem ordered (A : Full) : ∃ x ∈ A.val, ∃ y ∈ A.val, x < y := by
  have hi : A.val.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp ((aleph0_le_aleph _).trans A.property.ge))
  obtain ⟨x,hx⟩ := hi.nonempty
  obtain ⟨y,hy,h⟩ := hi.exists_notMem_finite (finite_singleton x)
  rcases lt_or_gt_of_ne (show y ≠ x from fun e => h e) with a | a
  · exact ⟨y,hy,x,hx,a⟩
  · exact ⟨x,hx,y,hy,a⟩

/-- Only actual common neighbours in the same host colour test an edge. -/
def Local (g : Sym2 Vtx → ℕ) (x y z : Vtx) : Prop :=
  g s(x,z) = g s(x,y) ∧ g s(y,z) = g s(x,y)

def Positive (g : Sym2 Vtx → ℕ) (e : Ticket) : Prop := g s(e.x,e.y) ≠ 0

/-- The all-false pattern is absent among the selected predecessors.
Any two of them joined by an old edge of the same label and host colour
must have different bits there. -/
theorem negative_of_menus (g : Sym2 Vtx → ℕ) (h : Menus (Local g) (Positive g)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨C,hit⟩ := (menus_iff_persistent _ _).mp h
  let E (k : ℕ) (p : Sym2 Vtx) :=
    g p = k.unpair.1 ∧ g p ≠ 0 ∧ ∃ x y : Vtx, x < y ∧ p = s(x,y) ∧
      Works (Local g) C univ ⟨x,y,k.unpair.2⟩
  have marked {k : ℕ} {x y : Vtx} (lt : x < y) (a : E k s(x,y)) :
      C y x k.unpair.2 = true := by
    obtain ⟨_,_,i,j,hij,eq,w⟩ := a
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact w.1
    · exact (lt_asymm lt hij).elim
  apply LinkRefinement.negative_of_link_colouring _ E (fun _ _ _ => 0)
  · intro k z x y hx hy _ a b d _
    obtain ⟨base,_,i,j,lt,eq,w⟩ := d
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact w.2 z (mem_univ _) hy ⟨a.1.trans base.symm,b.1.trans base.symm⟩
        ((marked hx a).trans (marked hy b).symm)
    · rw [Sym2.eq_swap] at base
      exact w.2 z (mem_univ _) hx ⟨b.1.trans base.symm,a.1.trans base.symm⟩
        ((marked hy b).trans (marked hx a).symm)
  · intro A ha
    obtain ⟨e,⟨hx,hy,lt⟩,pos,w⟩ := hit ⟨A,ha⟩
    refine ⟨Nat.pair (g s(e.x,e.y)) e.m,e.x,hx,e.y,hy,lt.ne,?_⟩
    unfold E
    rw [Nat.unpair_pair]
    exact ⟨rfl,pos,e.x,e.y,lt,rfl,w⟩

theorem negative_iff_local :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g, Menus (Local g) (Positive g) := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨g,hg⟩ := not_forall.mp hn
    refine ⟨g,(menus_iff_persistent _ _).mpr ⟨fun _ _ _ => true,?_⟩⟩
    intro A
    have edge : ∃ x ∈ A.val, ∃ y ∈ A.val, x < y ∧ g s(x,y) ≠ 0 := by
      by_contra! bad
      refine hg (Or.inl ⟨A.val,?_,A.property⟩)
      intro x hx y hy ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact bad x hx y hy lt
      · rw [Sym2.eq_swap]
        exact bad y hy x hx lt
    obtain ⟨x,hx,y,hy,lt,pos⟩ := edge
    refine ⟨⟨x,y,0⟩,⟨hx,hy,lt⟩,pos,rfl,?_⟩
    intro z _ hz test
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
    exact (hg (Or.inr ⟨n,x,y,z,lt.ne,(lt.trans hz).ne,hz.ne,eq,
      test.1.trans eq,test.2.trans eq⟩)).elim
  · rintro ⟨g,h⟩
    exact negative_of_menus g h

/-- Even fixing one ordered pair in each full set does not suffice
if its label is allowed to escape every finite bound. Every finite
batch can then pass against the entire future, even for Whole. -/
theorem escaping_labels :
    ∃ x y : Full → Vtx, (∀ A, x A ∈ A.val ∧ y A ∈ A.val ∧ x A < y A) ∧
      ∀ F : Finset Full, ∃ C : Code, ∀ A ∈ F, ∃ m : ℕ,
        Works Whole C univ ⟨x A,y A,m⟩ := by
  classical
  choose x hx y hy lt using ordered
  refine ⟨x,y,fun A => ⟨hx A,hy A,lt A⟩,?_⟩
  intro F
  obtain ⟨idx⟩ := (Cardinal.le_def F ℕ).mp
    ((lt_aleph0_of_finite F).le.trans mk_nat.ge)
  let C : Code := fun _ w m => decide (∃ a : F, idx a = m ∧ x a.val = w)
  refine ⟨C,?_⟩
  intro A ha
  let a : F := ⟨A,ha⟩
  refine ⟨idx a,decide_eq_true ⟨a,rfl,rfl⟩,?_⟩
  intro z _ _ _
  have left : C z (x A) (idx a) = true := decide_eq_true ⟨a,rfl,rfl⟩
  have right : C z (y A) (idx a) = false := by
    apply decide_eq_false
    rintro ⟨b,hb,eq⟩
    rw [idx.injective hb] at eq
    exact (lt A).ne eq
  change C z (x A) (idx a) ≠ C z (y A) (idx a)
  rw [left,right]
  decide

/-- An adversary can choose the labelled edge after seeing the bits.
One of finitely many demands still loses every option inside S. -/
def Trap (W : Full → Set Ticket) (S : Set Vtx) : Prop :=
  ∃ F : Finset Full, ∀ b : Vtx → ℕ → Bool, ∃ A ∈ F, ∀ e ∈ W A,
    e.x ∈ S ∧ e.y ∈ S ∧ b e.x e.m = b e.y e.m

private theorem trap_mono {W : Full → Set Ticket} {S T : Set Vtx}
    (sub : S ⊆ T) (h : Trap W S) : Trap W T := by
  obtain ⟨F,hf⟩ := h
  refine ⟨F,?_⟩
  intro b
  obtain ⟨A,ha,he⟩ := hf b
  exact ⟨A,ha,fun e h => ⟨sub (he e h).1,sub (he e h).2.1,(he e h).2.2⟩⟩

private theorem finite_trap (small : (2 : Cardinal.{0}) ^ ℵ₀ < ℵ_ (ω + 1))
    (W : Full → Set Ticket) (fin : ∀ A, (W A).Finite)
    (valid : ∀ A, ∀ e ∈ W A, Valid A e)
    (R : Set Vtx) (big : #R = ℵ_ (ω + 1)) : Trap W R := by
  classical
  by_contra! bad
  unfold Trap at bad
  push Not at bad
  choose c avoid using bad
  let U : Ultrafilter (Finset Full) := Ultrafilter.of atTop
  obtain ⟨b,hb⟩ := bit_limit U (fun i (p : Vtx × ℕ) => c i p.1 p.2)
  let f (x : Vtx) (m : ℕ) := b (x,m)
  have count : #(ℕ → Bool) < ℵ_ (ω + 1) := by
    simpa only [mk_arrow,Cardinal.lift_id,mk_bool,mk_nat] using small
  obtain ⟨p,hp⟩ := DegreeProfile.exists_large_piece DegreeProfile.kappa_regular big count
    (fun p => {x ∈ R | f x = p}) (fun x hx => mem_iUnion.mpr ⟨f x,hx,rfl⟩)
    (fun _ _ h => h.1)
  let A : Full := ⟨_,hp⟩
  have seen : ∀ᶠ i : Finset Full in U, A ∈ i :=
    ((eventually_ge_atTop ({A} : Finset Full)).filter_mono
      (Ultrafilter.of_le _)).mono fun _ h => h (Finset.mem_singleton_self _)
  have sep : ∀ᶠ i : Finset Full in U, ∃ e ∈ W A, c i e.x e.m ≠ c i e.y e.m := by
    refine seen.mono ?_
    intro i ha
    obtain ⟨e,he,h⟩ := avoid i A ha
    obtain ⟨hx,hy,_⟩ := valid A e he
    exact ⟨e,he,h hx.1 hy.1⟩
  obtain ⟨e,he,diff⟩ := (Ultrafilter.eventually_exists_mem_iff (fin A)).mp sep
  obtain ⟨hx,hy,_⟩ := valid A e he
  obtain ⟨_,hd,a,d⟩ := (diff.and ((hb (e.x,e.m)).and (hb (e.y,e.m)))).exists
  have eq : f e.x = f e.y := hx.2.trans hy.2.symm
  exact hd (a.trans ((congrFun eq e.m).trans d.symm))

/-- One bounded prefix works against arbitrary subsequent changes to
the cuts and to the choices within the menus, even after a fresh deletion.
Only the finite list of defeated demands can depend on the deletion. -/
theorem robust_prefix (small : (2 : Cardinal.{0}) ^ ℵ₀ < ℵ_ (ω + 1))
    (W : Full → Set Ticket) (fin : ∀ A, (W A).Finite)
    (valid : ∀ A, ∀ e ∈ W A, Valid A e) :
    ∃ a : Vtx, ∀ E : Set Vtx, #E < ℵ_ ω → Trap W (Iic a \ E) := by
  classical
  have localPool (R : Set Vtx) (_ : R ⊆ univ) :
      ∃ P ⊆ R, #P ≤ ℵ_ ω ∧ ∀ _y ∈ R, _y ∉ P → Trap W P := by
    by_cases hr : #R ≤ ℵ_ ω
    · exact ⟨R,subset_rfl,hr,fun _ h hn => (hn h).elim⟩
    have big := le_antisymm ((mk_set_le R).trans mk_Vtx.le)
      (succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr (lt_of_not_ge hr)))
    obtain ⟨F,hf⟩ := finite_trap small W fin valid R big
    let L := ⋃ A ∈ (F : Set Full), W A
    have hL : L.Finite := F.finite_toSet.biUnion (fun A _ => fin A)
    let P := R ∩ (Ticket.x '' L ∪ Ticket.y '' L)
    have hp : P.Finite := ((hL.image _).union (hL.image _)).subset inter_subset_right
    have := hp.fintype
    refine ⟨P,inter_subset_left,(lt_aleph0_of_finite P).le.trans (aleph0_le_aleph _),
      fun _ _ _ => ⟨F,?_⟩⟩
    intro b
    obtain ⟨A,ha,h⟩ := hf b
    refine ⟨A,ha,?_⟩
    intro e he
    have hl : e ∈ L := mem_iUnion₂.mpr ⟨A,ha,he⟩
    exact ⟨⟨(h e he).1,Or.inl ⟨e,hl,rfl⟩⟩,⟨(h e he).2.1,Or.inr ⟨e,hl,rfl⟩⟩,(h e he).2.2⟩
  obtain ⟨D,_,hd,h⟩ := RainbowClique.amplify_pools (aleph0_le_aleph ω) univ
    (fun S _ => Trap W S) (fun sub h => trap_mono sub h) localPool
  have bounded : ∃ a : Vtx, ∀ x ∈ D, x < a := by
    by_contra! hn
    have cof : IsCofinal D := fun a => by
      obtain ⟨x,hx,ha⟩ := hn a
      exact ⟨x,hx,ha⟩
    have hh := (Order.cof_le cof).trans hd
    rw [Ordinal.cof_toType, ← succ_aleph_omega, (isRegular_succ (aleph0_le_aleph ω)).cof_ord] at hh
    exact (Order.lt_succ _).not_ge hh
  obtain ⟨a,ha⟩ := bounded
  exact ⟨a,fun E he => trap_mono (fun x hx => ⟨(ha x hx.1).le,hx.2⟩)
    (h a (mem_univ _) (fun hh => (lt_irrefl a) (ha a hh)) E he)⟩

/-- For separation against the entire past, even changing every bit
at every stage cannot improve the continuum threshold. -/
theorem whole_iff :
    Menus Whole (fun _ => True) ↔ (ℵ_ (ω + 1) : Cardinal.{0}) ≤ 2 ^ ℵ₀ := by
  classical
  rw [menus_iff_persistent]
  constructor
  · rintro ⟨C,hit⟩
    by_contra! small
    have later (x : Vtx) : ∃ y, x < y := by
      by_contra! h
      have hl := mk_le_mk_of_subset (show (univ : Set Vtx) ⊆ Iic x from fun y _ => h y)
      rw [mk_univ] at hl
      exact (mk_Iic_lt x (by rw [mk_Vtx, type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)).not_ge hl
    have : Nonempty Vtx := mk_ne_zero_iff.mp (mk_Vtx.trans_ne (aleph_pos _).ne')
    choose e valid _ hw using hit
    obtain ⟨a,trap⟩ := robust_prefix small (fun A => {e A}) (fun _ => finite_singleton _)
      (by rintro A _ rfl; exact valid A)
    obtain ⟨z,hz⟩ := later a
    obtain ⟨F,hf⟩ := trap ∅ (by simpa using (aleph_pos (ω : Ordinal.{0})))
    obtain ⟨A,_,bad⟩ := hf (C z)
    obtain ⟨_,hy,eq⟩ := bad (e A) rfl
    exact (hw A).2 z (mem_univ _) (lt_of_le_of_lt hy.1 hz) trivial eq
  · intro hc
    obtain ⟨f⟩ := (Cardinal.le_def Vtx (ℕ → Bool)).mp (by
      simpa only [mk_Vtx,mk_arrow,Cardinal.lift_id,mk_bool,mk_nat] using hc)
    let C : Code := fun y x m => decide (f x m ≠ f y m)
    refine ⟨C,?_⟩
    intro A
    obtain ⟨x,hx,y,hy,lt⟩ := ordered A
    have diff : ∃ m, f x m ≠ f y m := by
      by_contra! h
      exact lt.ne (f.injective (funext h))
    obtain ⟨m,hm⟩ := diff
    refine ⟨⟨x,y,m⟩,⟨hx,hy,lt⟩,trivial,decide_eq_true hm,?_⟩
    intro z _ _ _
    change decide (f x m ≠ f z m) ≠ decide (f y m ≠ f z m)
    cases ex : f x m <;> cases ey : f y m <;> cases ez : f z m <;> simp_all only [ne_eq,
      not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
      not_false_eq_true]

end Erdos1168.PatternCompactness

#print axioms Erdos1168.PatternCompactness.compact
#print axioms Erdos1168.PatternCompactness.whole_iff
#print axioms Erdos1168.PatternCompactness.negative_of_menus
#print axioms Erdos1168.PatternCompactness.negative_iff_local
#print axioms Erdos1168.PatternCompactness.escaping_labels
#print axioms Erdos1168.PatternCompactness.robust_prefix
