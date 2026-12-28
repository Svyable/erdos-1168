module

public import Erdos1218.ZeroCopies

/-! # Simultaneous zero copies

Discard the union of all small trace classes before choosing the endpoint.
The same uncountable clique then works for every countable subtest,
with a full set of endpoints for each subtest.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR Erdos1168.RainbowClique
open Erdos1168.ZeroCopies

namespace Erdos1168.SynchronizedCopies

variable {V : Type} (c : Sym2 V → ℕ)

def Trace (A S : Set V) (y : V) : Set V :=
  {z ∈ A | ∀ d ∈ S, c s(d,z) = c s(d,y)}

/-- At most μ exceptions suffice for all coordinate sets of size at most θ at once. -/
theorem frequent {μ θ : Cardinal.{0}} (htheta : ℵ₀ ≤ θ) (hc : 2 ^ θ ≤ μ)
    (P A : Set V) (hp : #P ≤ 2 ^ ℵ₀) :
    ∃ E : Set V, #E ≤ μ ∧ ∀ y ∈ A, y ∉ E →
      ∀ S ⊆ P, #S ≤ θ → μ < #(Trace c A S y) := by
  classical
  let I := {s : Set (P × ℕ) // #s ≤ θ}
  have hC : ℵ₀ ≤ (2 : Cardinal.{0}) ^ θ := htheta.trans (cantor _).le
  have prod : #(P × ℕ) ≤ 2 ^ θ := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
    exact (mul_le_mul' (hp.trans (power_le_power_left (by simp) htheta)) hC).trans
      (mul_eq_self hC).le
  have hi : #I ≤ μ := by
    refine (mk_bounded_set_le (P × ℕ) θ).trans ?_
    refine (power_le_power_right (max_le prod hC)).trans ?_
    rwa [← power_mul, mul_eq_self htheta]
  let cell (i : I) := {z ∈ A | ∀ p ∈ i.val, c s(p.1.val,z) = p.2}
  let bad (i : I) := if #(cell i) ≤ μ then cell i else ∅
  have small (i : I) : #(bad i) ≤ μ := by
    unfold bad
    split
    · assumption
    · simp
  refine ⟨⋃ i, bad i,(mk_iUnion_le_mul bad small).trans
    ((mul_le_mul' hi le_rfl).trans (mul_eq_self (hC.trans hc)).le),?_⟩
  intro y hy hout S hs count
  let tag (x : S) : P × ℕ := (⟨x.val,hs x.property⟩,c s(x.val,y))
  let i : I := ⟨range tag,mk_range_le.trans count⟩
  have sub : cell i ⊆ Trace c A S y := by
    intro z hz
    exact ⟨hz.1,fun d hd => hz.2 (tag ⟨d,hd⟩) (mem_range_self _)⟩
  by_contra! h
  apply hout
  refine mem_iUnion.mpr ⟨i,?_⟩
  unfold bad
  rw [ite_eq_left ((mk_le_mk_of_subset sub).trans h)]
  refine ⟨hy,?_⟩
  rintro _ ⟨x,rfl⟩
  rfl

/-- One fixed P works for every large family B. For all but μ endpoints
in B, each countable test admits an uncountable clique of copies. Every
part of size at most θ of this very clique is shared by more than μ endpoints
of B agreeing on the original test. -/
theorem synchronized {μ θ : Cardinal.{0}} (htheta : ℵ₀ ≤ θ) (hc : 2 ^ θ ≤ μ)
    (ht : NoPositiveTriangle c) (a : V) :
    ∃ P : Set V, #P ≤ 2 ^ ℵ₀ ∧ ∀ B : Set V, μ < #B →
      ∃ E : Set V, #E ≤ μ ∧ ∀ y ∈ B, y ∉ P → y ∉ E →
        ∀ D ⊆ P, Set.Countable D →
        ∃ Z ⊆ P \ D, ℵ₀ < #Z ∧ ZeroOn c Z ∧
          (∀ x ∈ Z, c s(x,y) = 0 ∧ ∀ d ∈ D, c s(d,x) = c s(d,y)) ∧
          ∀ T ⊆ Z, #T ≤ θ →
            μ < #{z ∈ B \ P | (∀ x ∈ T, c s(x,z) = 0) ∧
              ∀ d ∈ D, c s(d,z) = c s(d,y)} := by
  obtain ⟨P,_,hp,copies⟩ := zero_copy_cliques c ht a
  refine ⟨P,hp,?_⟩
  intro B _hb
  obtain ⟨E,he,freq⟩ := frequent c htheta hc P (B \ P) hp
  refine ⟨E,he,?_⟩
  intro y hy out good D hd count
  obtain ⟨Z,hz,size,zero,matchD⟩ := copies y out D hd count
  refine ⟨Z,hz,size,zero,matchD,?_⟩
  intro T hT ct
  have sub : T ⊆ P := fun _ h => (hz (hT h)).1
  have hdsize := (mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr count)).trans htheta
  have sz := (mk_union_le T D).trans ((add_le_add ct hdsize).trans (add_eq_self htheta).le)
  refine (freq y ⟨hy,out⟩ good _ (union_subset sub hd) sz).trans_le
    (mk_le_mk_of_subset ?_)
  intro z h
  exact ⟨h.1,fun x hx => (h.2 x (Or.inl hx)).trans (matchD x (hT hx)).1,
    fun d h' => h.2 d (Or.inr h')⟩

/-- If 2^aleph-one fits below the successor, a single uncountable
zero clique is joined in zero to a full set, even after a countable test. -/
theorem uncountable_rectangle {μ : Cardinal.{0}} (hc : 2 ^ Order.succ ℵ₀ ≤ μ)
    (ht : NoPositiveTriangle c) (a : V) :
    ∃ P : Set V, #P ≤ 2 ^ ℵ₀ ∧ ∀ B : Set V, μ < #B →
      ∀ D ⊆ P, Set.Countable D →
        ∃ Z ⊆ P \ D, #Z = Order.succ ℵ₀ ∧ ZeroOn c Z ∧
          ∃ Y ⊆ B \ P, μ < #Y ∧
            ∀ x ∈ Z, ∀ y ∈ Y, c s(x,y) = 0 ∧ ∀ d ∈ D, c s(d,x) = c s(d,y) := by
  obtain ⟨P,hp,all⟩ := synchronized c (Order.le_succ _) hc ht a
  refine ⟨P,hp,?_⟩
  intro B hb D hd count
  obtain ⟨E,he,good⟩ := all B hb
  have hC : (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ :=
    (power_le_power_left (by simp) (Order.le_succ _)).trans hc
  have outside : ¬ B ⊆ P ∪ E := fun h => hb.not_ge ((mk_le_mk_of_subset h).trans
    ((mk_union_le _ _).trans ((add_le_add (hp.trans hC) he).trans
      (add_eq_self ((cantor _).le.trans hC)).le)))
  obtain ⟨y,hy,ho⟩ := Set.not_subset.mp outside
  obtain ⟨W,hw,large,zero,agree,shared⟩ :=
    good y hy (fun h => ho (Or.inl h)) (fun h => ho (Or.inr h)) D hd count
  obtain ⟨Z,hz,size⟩ := le_mk_iff_exists_subset.mp (Order.succ_le_of_lt large)
  refine ⟨Z,hz.trans hw,size,fun x hx z h => zero x (hz hx) z (hz h),_,
    fun _ h => h.1,shared Z hz size.le,?_⟩
  exact fun x hx _ h => ⟨h.2.1 x hx,fun d h' =>
    ((agree x (hz hx)).2 d h').trans (h.2.2 d h').symm⟩

end Erdos1168.SynchronizedCopies

#print axioms Erdos1168.SynchronizedCopies.synchronized
#print axioms Erdos1168.SynchronizedCopies.uncountable_rectangle
