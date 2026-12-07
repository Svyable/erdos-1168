module

public import Easton
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Boolean-name interpretation of the Easton decision bound

A name is a genuine Tau Ceti Boolean-weighted name, and a decision is
Boolean equality to a canonical ground pre-set. Distinct ground codes
must be extensionally inequivalent. The completion map is the actual
Tau Ceti dense completion interface. We do not construct a generic
extension or infer a full model of ZFC from these statements.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open Erdos1168TauCetiProbe Erdos1168Easton

universe u v

namespace Erdos1168Boolean

variable {P Q X : Type u} [Preorder P] [Preorder Q]
variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Decide a genuine Boolean name by a canonical name of a ground value. -/
def decides (e : CompletionMap (P × Q) B) (code : X → PSet.{u})
    (t : BName.{v,u} B) (p : P) (q : Q) (x : X) : Prop :=
  e (p,q) ≤ BName.eqVal t (code x).toBName

/-- Boolean equality of a name with two distinct canonical values is
incompatible. The sole coding hypothesis is extensional injectivity. -/
theorem decides_consistent (e : CompletionMap (P × Q) B)
    (code : X → PSet.{u})
    (hc : ∀ x y, (code x).Equiv (code y) → x = y)
    (t : BName.{v,u} B) :
    Consistent (decides e code t) := by
  intro p q p' q' x y hx hy hp hq
  obtain ⟨r,hr,hr'⟩ := hp
  obtain ⟨s,hs,hs'⟩ := hq
  by_contra hne
  have hzero : BName.eqVal ((code x).toBName : BName.{v,u} B)
      (code y).toBName = ⊥ :=
    BName.eqVal_toBName_of_not_equiv (fun h => hne (hc x y h))
  have hx' : e (r,s) ≤ BName.eqVal t (code x).toBName :=
    (OrderHomClass.mono e (show (r,s) ≤ (p,q) from ⟨hr,hs⟩)).trans hx
  have hy' : e (r,s) ≤ BName.eqVal t (code y).toBName :=
    (OrderHomClass.mono e (show (r,s) ≤ (p',q') from ⟨hr',hs'⟩)).trans hy
  have hxx : e (r,s) ≤ BName.eqVal (code x).toBName t := by
    rw [BName.eqVal_comm]
    exact hx'
  have hle := (le_inf hxx hy').trans
    (BName.eqVal_trans (code x).toBName t (code y).toBName)
  rw [hzero] at hle
  exact e.ne_bot (r,s) (le_bot_iff.mp hle)

/-- Strengthening a condition preserves its decision. -/
theorem decides_mono (e : CompletionMap (P × Q) B)
    (code : X → PSet.{u}) (t : BName.{v,u} B)
    {p p' : P} {q q' : Q} {x : X}
    (hp : p' ≤ p) (hq : q' ≤ q) (h : decides e code t p q x) :
    decides e code t p' q' x :=
  (OrderHomClass.mono e (show (p',q') ≤ (p,q) from ⟨hp,hq⟩)).trans h

/-- Exact bridge: a ground value is a possible decision below (p,q)
iff its Boolean equality value meets the image of (p,q). Density of
the completion is essential in the reverse direction. -/
theorem possible_iff_inf_ne_bot (e : CompletionMap (P × Q) B)
    (code : X → PSet.{u}) (t : BName.{v,u} B) (p : P) (q : Q) (x : X) :
    x ∈ values (decides e code t) p q ↔
      e (p,q) ⊓ BName.eqVal t (code x).toBName ≠ ⊥ := by
  constructor
  · rintro ⟨a,ha,b,hb,hdec⟩ hzero
    have hle : e (a,b) ≤ e (p,q) ⊓ BName.eqVal t (code x).toBName :=
      le_inf (OrderHomClass.mono e (show (a,b) ≤ (p,q) from ⟨ha,hb⟩)) hdec
    rw [hzero] at hle
    exact e.ne_bot (a,b) (le_bot_iff.mp hle)
  · intro h
    obtain ⟨z,hz,hdec⟩ := e.exists_le_apply_le_of_inf_ne_bot h
    exact ⟨z.1,hz.1,z.2,hz.2,hdec⟩

/-- When the name is Boolean-valued in the coded ground set at a
condition, a stronger condition decides one canonical member. This
proves density under the appropriate local membership hypothesis. -/
theorem decide_of_membership (e : CompletionMap (P × Q) B)
    (code : X → PSet.{u}) (t : BName.{v,u} B) (p : P) (q : Q)
    (hmem : e (p,q) ≤ BName.memVal t ((PSet.mk X code).toBName)) :
    ∃ a ≤ p, ∃ b ≤ q, ∃ x, decides e code t a b x := by
  classical
  have hm : BName.memVal t ((PSet.mk X code).toBName) =
      ⨆ x, BName.eqVal t (code x).toBName := by
    rw [PSet.toBName_mk, BName.memVal_mk]
    simp
  rw [hm] at hmem
  by_contra hn
  have hz (x : X) : e (p,q) ⊓ BName.eqVal t (code x).toBName = ⊥ := by
    by_contra h
    obtain ⟨a,ha,b,hb,hd⟩ := (possible_iff_inf_ne_bot e code t p q x).mpr h
    exact hn ⟨a,ha,b,hb,x,hd⟩
  have hzero : e (p,q) ⊓ (⨆ x, BName.eqVal t (code x).toBName) = ⊥ := by
    rw [inf_iSup_eq]
    exact iSup_eq_bot.mpr hz
  exact e.ne_bot (p,q) (by rwa [inf_eq_left.mpr hmem] at hzero)

/-- A Boolean name's possible canonical values below a condition
determine all of its local membership truth in the ground set. -/
theorem restrict_membership (e : CompletionMap (P × Q) B)
    (code : X → PSet.{u}) (t : BName.{v,u} B) (p : P) (q : Q)
    (S : Set X) (hS : values (decides e code t) p q ⊆ S) :
    e (p,q) ⊓ BName.memVal t ((PSet.mk X code).toBName) ≤
      BName.memVal t ((PSet.mk S (fun x => code x.1)).toBName) := by
  classical
  have hfull : BName.memVal t ((PSet.mk X code).toBName) =
      ⨆ x, BName.eqVal t (code x).toBName := by
    rw [PSet.toBName_mk, BName.memVal_mk]
    simp
  have hsub : BName.memVal t ((PSet.mk S (fun x => code x.1)).toBName) =
      ⨆ x : S, BName.eqVal t (code x.1).toBName := by
    rw [PSet.toBName_mk, BName.memVal_mk]
    simp
  rw [hfull,hsub,inf_iSup_eq]
  apply iSup_le
  intro x
  by_cases hx : x ∈ S
  · exact inf_le_right.trans (le_iSup (fun y : S => BName.eqVal t (code y.1).toBName) ⟨x,hx⟩)
  · have hz : e (p,q) ⊓ BName.eqVal t (code x).toBName = ⊥ := by
      by_contra hn
      exact hx (hS ((possible_iff_inf_ne_bot e code t p q x).mpr hn))
    rw [hz]
    exact bot_le

/-- Boolean Easton covering theorem for a ground-indexed family of actual
names. A pure-tail strengthening and one ground set of cardinal ≤ μ
suffice to cover every name's local membership in the full ground set.
No total-membership assumption is necessary: the implication is local. -/
theorem boolean_easton_cover {I : Type u}
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (hP : AntichainBound P μ) (hQ : IsLtClosed (Order.succ μ) Q)
    (e : CompletionMap (P × Q) B) (code : X → PSet.{u})
    (hc : ∀ x y, (code x).Equiv (code y) → x = y)
    (t : I → BName.{v,u} B) (p : P) (q : Q) :
    ∃ q' ≤ q, ∃ S : Set X, #S ≤ μ ∧ ∀ i,
      e (p,q') ⊓ BName.memVal (t i) ((PSet.mk X code).toBName) ≤
        BName.memVal (t i) ((PSet.mk S (fun x => code x.1)).toBName) := by
  obtain ⟨q',hq',hrange⟩ := product_range_bound μ hμ hI hP hQ
    (fun i => decides e code (t i)) (fun i => decides_consistent e code hc (t i)) p q
  let S : Set X := ⋃ i : I, values (decides e code (t i)) p q'
  refine ⟨q',hq',S,hrange,fun i => ?_⟩
  exact restrict_membership e code (t i) p q' S
    (subset_iUnion (fun j : I => values (decides e code (t j)) p q') i)

end Erdos1168Boolean

#print axioms Erdos1168Boolean.decides_consistent
#print axioms Erdos1168Boolean.decides_mono
#print axioms Erdos1168Boolean.possible_iff_inf_ne_bot
#print axioms Erdos1168Boolean.decide_of_membership
#print axioms Erdos1168Boolean.restrict_membership
#print axioms Erdos1168Boolean.boolean_easton_cover
