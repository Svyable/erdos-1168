module

public import Erdos1218.EdgeBudgets
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

/-! # Charging one edge per triangle

Give each edge a finite list of third vertices. Each triangle must be
recorded on at least one of its three edges. A recorded triangle can
account for at most three pages, one at each choice of base. The
budgets 3 times the list lengths therefore exclude a finite web.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.EdgeBudgets

def Pays (G : Set Edge) (L : Edge → Finset Vtx) : Prop :=
  ∀ x y z : Vtx, x ≠ y → x ≠ z → y ≠ z →
    s(x,y) ∈ G → s(x,z) ∈ G → s(y,z) ∈ G →
    z ∈ L s(x,y) ∨ y ∈ L s(x,z) ∨ x ∈ L s(y,z)

def cost (L : Edge → Finset Vtx) (e : Edge) : ℕ := 3 * (L e).card

/-- Decode the base and tip from a recorded triangle. The tag selects
the recorded edge itself or one of the two other edges. -/
private noncomputable def page (p : Edge) (t : Vtx) (tag : Option Bool) : Edge × Vtx :=
  match tag with
  | none => (p,t)
  | some b => Sym2.lift ⟨fun x y : Vtx =>
      if b then (s(min x y,t),max x y) else (s(max x y,t),min x y),
      fun x y => by dsimp only; rw [min_comm x y,max_comm x y]⟩ p

private theorem side (x z t : Vtx) :
    ∃ tag, page s(x,z) t tag = (s(x,t),z) := by
  rcases le_total x z with h | h
  · exact ⟨some true,by
      change (s(min x z,t),max x z) = _
      rw [min_eq_left h,max_eq_right h]⟩
  · exact ⟨some false,by
      change (s(max x z,t),min x z) = _
      rw [max_eq_left h,min_eq_right h]⟩

private abbrev Token (L : Edge → Finset Vtx) (e : Edge) :=
  (↥(L e) × Option Bool)

private theorem count (L : Edge → Finset Vtx) (e : Edge) :
    Fintype.card (Option (Token L e)) = cost L e + 1 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_coe,Fintype.card_option,
    Fintype.card_bool]
  exact congrArg (· + 1) (Nat.mul_comm _ 3)

/-- This is a local statement about a single finite graph. -/
theorem no_web_of_pays_le {w : Edge → ℕ} {G : Set Edge} {L : Edge → Finset Vtx}
    (pay : Pays G L) (F : Finset Edge) (sub : (F : Set Edge) ⊆ G)
    (off : ∀ x : Vtx, s(x,x) ∉ G) (bound : ∀ e ∈ F, cost L e ≤ w e) : ¬ Web w F := by
  classical
  intro web
  let P := Σ e : F, Token L e.val
  let Q := Σ e : F, Option (Token L e.val)
  let decode (u : P) := page u.1.val u.2.1.val u.2.2
  have arm (e : Edge) (he : e ∈ F) :
      ∃ z : Option (Token L e) ↪ Vtx, ∀ i, ∃ u : P, decode u = (e,z i) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ne : x ≠ y := by
        intro h
        subst y
        exact off x (sub he)
      obtain ⟨z,hz⟩ := web.2 x y he
      let up : Fin (cost L s(x,y) + 1) ↪ Fin (w s(x,y) + 1) :=
        ⟨Fin.castLE (Nat.succ_le_succ (bound _ he)),fun _ _ h => Fin.ext (congrArg (fun a : Fin (w s(x,y) + 1) => a.val) h)⟩
      let idx := (Fintype.equivFinOfCardEq (count L s(x,y))).toEmbedding.trans up
      refine ⟨idx.trans z,?_⟩
      intro i
      obtain ⟨hx,hy,a,b,_,_⟩ := hz (idx i)
      rcases pay x y _ ne hx hy (sub he) (sub a) (sub b) with h | h | h
      · exact ⟨⟨⟨_,he⟩,⟨_,h⟩,none⟩,rfl⟩
      · obtain ⟨tag,eq⟩ := side x (z (idx i)) y
        exact ⟨⟨⟨_,a⟩,⟨_,h⟩,tag⟩,eq⟩
      · obtain ⟨tag,eq⟩ := side y (z (idx i)) x
        rw [Sym2.eq_swap (a := y) (b := x)] at eq
        exact ⟨⟨⟨_,b⟩,⟨_,h⟩,tag⟩,eq⟩
  choose z hz using fun e : F => arm e.val e.property
  have charge (q : Q) : ∃ u : P, decode u = (q.1.val,z q.1 q.2) := hz q.1 q.2
  choose f hf using charge
  let put (u : P) : Q := ⟨u.1,some u.2⟩
  have inj : Function.Injective (fun q => put (f q)) := by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have hp : Function.Injective put := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      obtain ⟨rfl,eq⟩ := Sigma.mk.inj he
      have xy : x = y := Option.some.inj (eq_of_heq eq)
      subst y
      rfl
    have eq := (hf ⟨e,i⟩).symm.trans ((congrArg decode (hp h)).trans (hf ⟨d,j⟩))
    have ed : e = d := Subtype.ext (congrArg Prod.fst eq)
    subst d
    exact congrArg (Sigma.mk e) ((z e).injective (congrArg Prod.snd eq))
  obtain ⟨e,he⟩ := web.1
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective inj ⟨⟨e,he⟩,none⟩
  let full (v : Q) : Prop := v.2.isSome = true
  have yes : full (put (f q)) := by simp [full,put]
  rw [show put (f q) = _ from hq] at yes
  simp [full] at yes

theorem no_web_of_pays {G : Set Edge} {L : Edge → Finset Vtx}
    (pay : Pays G L) (F : Finset Edge) (sub : (F : Set Edge) ⊆ G)
    (off : ∀ x : Vtx, s(x,x) ∉ G) : ¬ Web (cost L) F :=
  no_web_of_pays_le pay F sub off (fun _ _ => le_rfl)

/-- A countable refinement with an explicit local bound. No global
upper bound on the finite numbers of charges is needed. -/
theorem refine_of_pays {G : Set Edge} {L : Edge → Finset Vtx}
    (pay : Pays G L) (off : ∀ x : Vtx, s(x,x) ∉ G) : Fits (cost L) G := by
  apply finite_to_global
  intro F sub
  by_contra bad
  obtain ⟨H,hh,crit⟩ := shrink _ _ bad
  exact no_web_of_pays pay H (fun _ h => sub (hh h)) off crit.web

theorem negative_iff_charges :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g : Edge → ℕ, Hits g ∧ ∀ n : ℕ, ∃ D : Set Vtx, #D ≤ ℵ_ ω ∧
        ∃ L : Edge → Finset Vtx, Pays (Layer g n D) L := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨g,hg⟩ := not_forall.mp hn
    refine ⟨g,fun A ha hz => hg (Or.inl ⟨A,hz,ha⟩),?_⟩
    intro n
    refine ⟨∅,by simp,fun _ => ∅,?_⟩
    intro x y z a d f r s t
    exact (hg (Or.inr ⟨n,x,y,z,a,d,f,r.1,s.1,t.1⟩)).elim
  · rintro ⟨g,hit,charges⟩
    apply negative_iff_web_free.mpr
    refine ⟨g,hit,?_⟩
    intro n
    obtain ⟨D,small,L,pay⟩ := charges n
    exact ⟨D,small,cost L,fun F sub => no_web_of_pays pay F sub
      (fun _ h => h.2.1 (Sym2.mk_isDiag_iff.mpr rfl))⟩

/-- Freeze only capacities. The entire allocation may change on every
finite test. The failure of even this test is witnessed on a single
finite graph in one host colour, uniformly against all allocations. -/
theorem forced_free_triangle (g : Edge → ℕ) (hit : Hits g)
    (ram : CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ n : ℕ, ∀ D : Set Vtx, #D ≤ ℵ_ ω → ∀ w : Edge → ℕ,
      ∃ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D ∧ Critical w F ∧
        ∀ L : Edge → Finset Vtx, (∀ e ∈ F, cost L e ≤ w e) →
          ∃ x y z : Vtx, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
            s(x,y) ∈ F ∧ s(x,z) ∈ F ∧ s(y,z) ∈ F ∧
            z ∉ L s(x,y) ∧ y ∉ L s(x,z) ∧ x ∉ L s(y,z) := by
  obtain ⟨n,h⟩ := forced_critical g hit ram
  refine ⟨n,?_⟩
  intro D hd w
  obtain ⟨F,sub,crit,web⟩ := h D hd w
  refine ⟨F,sub,crit,?_⟩
  intro L bound
  have off : ∀ x : Vtx, s(x,x) ∉ (F : Set Edge) :=
    fun _ hx => (sub hx).2.1 (Sym2.mk_isDiag_iff.mpr rfl)
  have bad : ¬ Pays F L := fun pay =>
    no_web_of_pays_le pay F subset_rfl off bound web
  unfold Pays at bad
  push Not at bad
  exact bad

/-- An exact reduction with no infinite choice of payments required. -/
theorem negative_iff_finite_charges :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g : Edge → ℕ, Hits g ∧ ∀ n : ℕ, ∃ D : Set Vtx, #D ≤ ℵ_ ω ∧
        ∃ cap : Edge → ℕ, ∀ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D →
          ∃ L : Edge → Finset Vtx, Pays F L ∧ ∀ e ∈ F, (L e).card ≤ cap e := by
  constructor
  · intro hn
    obtain ⟨g,hit,h⟩ := negative_iff_charges.mp hn
    refine ⟨g,hit,?_⟩
    intro n
    obtain ⟨D,hd,L,pay⟩ := h n
    exact ⟨D,hd,fun e => (L e).card,fun _ sub =>
      ⟨L,fun x y z a b c r s t => pay x y z a b c (sub r) (sub s) (sub t),
        fun _ _ => le_rfl⟩⟩
  · rintro ⟨g,hit,test⟩ ram
    obtain ⟨n,force⟩ := forced_free_triangle g hit ram
    obtain ⟨D,hd,cap,h⟩ := test n
    obtain ⟨F,sub,_,bad⟩ := force D hd (fun e => 3 * cap e)
    obtain ⟨L,pay,le⟩ := h F sub
    obtain ⟨x,y,z,a,b,c,r,s,t,u,v,w⟩ :=
      bad L (fun e he => Nat.mul_le_mul_left 3 (le e he))
    exact (pay x y z a b c r s t).elim u (fun h' => h'.elim v w)

end Erdos1168.EdgeBudgets

#print axioms Erdos1168.EdgeBudgets.no_web_of_pays
#print axioms Erdos1168.EdgeBudgets.refine_of_pays
#print axioms Erdos1168.EdgeBudgets.negative_iff_charges
#print axioms Erdos1168.EdgeBudgets.forced_free_triangle
#print axioms Erdos1168.EdgeBudgets.negative_iff_finite_charges
