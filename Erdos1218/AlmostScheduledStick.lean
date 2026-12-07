module

public import Erdos1218.ScheduledStick

/-! # Almost scheduled guessing suffices for the negative arrow

Replace exact containment of one scheduled requirement in a large set
by fewer than the local budget many exceptions. Split each requirement
into that budget many disjoint large pieces, retaining the budget on the
number of requirements. One piece must avoid the exceptions.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR
open Erdos1168.ScheduledStick

namespace Erdos1168.AlmostScheduledStick

theorem exists_disjoint_large_pieces {V : Type} (μ : Cardinal.{0})
    (hμ : ℵ₀ ≤ μ) (S : Set V) (hS : Order.succ μ < #S) :
    ∃ P : μ.ord.ToType → Set V,
      (∀ i, P i ⊆ S) ∧
      (∀ i, Order.succ μ < #(P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) := by
  classical
  let τ := Order.succ (Order.succ μ)
  have hμτ : μ ≤ τ := (Order.le_succ μ).trans (Order.le_succ _)
  have hτ : τ ≤ #S := Order.succ_le_of_lt hS
  have hprod : #(μ.ord.ToType × τ.ord.ToType) ≤ #S := by
    simp only [mk_prod, Cardinal.lift_id, mk_ord_toType]
    exact ((mul_le_mul' hμτ le_rfl).trans
      (mul_eq_self (hμ.trans hμτ)).le).trans hτ
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
  let P (i : μ.ord.ToType) : Set V := range (fun j : τ.ord.ToType => (e (i,j)).1)
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro i x ⟨j, rfl⟩
    exact (e (i,j)).2
  · intro i
    let k (j : τ.ord.ToType) : P i := ⟨(e (i,j)).1, mem_range_self j⟩
    have hk : Function.Injective k := by
      intro j j' he
      have hval : (e (i,j)).1 = (e (i,j')).1 := congrArg (fun z : P i => z.1) he
      exact congrArg Prod.snd (e.injective (Subtype.ext hval))
    have hle := mk_le_of_injective hk
    rw [mk_ord_toType] at hle
    exact (Order.lt_succ (Order.succ μ)).trans_le hle
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    have he : e (j,b) = e (i,a) := Subtype.ext hb
    exact hij (congrArg Prod.fst (e.injective he)).symm

theorem exists_piece_subset {V I : Type} (P : I → Set V) (X : Set V)
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (S : Set V) (hsub : ∀ i, P i ⊆ S) (hsmall : #((S \ X) : Set V) < #I) :
    ∃ i, P i ⊆ X := by
  classical
  by_contra h
  have hb (i : I) : ∃ x, x ∈ P i ∧ x ∉ X := by
    by_contra! hn
    exact h ⟨i, hn⟩
  choose x hx using hb
  let e (i : I) : {x : V // x ∈ (S \ X : Set V)} := ⟨x i, hsub i (hx i).1, (hx i).2⟩
  have he : Function.Injective e := by
    intro i j hij
    by_contra hne
    have hval : x i = x j := congrArg (fun z : {x : V // x ∈ (S \ X : Set V)} => z.1) hij
    exact Set.disjoint_left.mp (hdis i j hne) (hx i).1 (hval.symm ▸ (hx j).1)
  exact (not_le_of_gt hsmall) (mk_le_of_injective he)

/-- Every requirement has an indexed collection of disjoint large pieces. -/
noncomputable def pieces (G : Schedule) (β : Vtx) (n : ℕ) (S : G.family β n) :
    (ℵ_ (n : Ordinal) : Cardinal.{0}).ord.ToType → Set Vtx :=
  (exists_disjoint_large_pieces _ (aleph0_le_aleph _) S.1 (G.large β n S)).choose

theorem pieces_spec (G : Schedule) (β : Vtx) (n : ℕ) (S : G.family β n) :
    (∀ i, pieces G β n S i ⊆ S.1) ∧
    (∀ i, Order.succ (ℵ_ (n : Ordinal)) < #(pieces G β n S i)) ∧
    (∀ i j, i ≠ j → Disjoint (pieces G β n S i) (pieces G β n S j)) :=
  (exists_disjoint_large_pieces _ (aleph0_le_aleph _) S.1 (G.large β n S)).choose_spec

noncomputable def refineSchedule (G : Schedule) : Schedule where
  family β n := range (fun p : G.family β n × (ℵ_ (n : Ordinal) : Cardinal.{0}).ord.ToType =>
    pieces G β n p.1 p.2)
  small β n := by
    apply mk_range_le.trans
    simp only [mk_prod, Cardinal.lift_id, mk_ord_toType]
    exact (mul_le_mul' (G.small β n) le_rfl).trans (mul_eq_self (aleph0_le_aleph _)).le
  large β n := by
    rintro ⟨T, p, rfl⟩
    exact (pieces_spec G β n p.1).2.1 p.2
  below β n := by
    rintro ⟨T, p, rfl⟩
    exact ((pieces_spec G β n p.1).1 p.2).trans (G.below β n p.1)

theorem negative_of_almost_guessing
    (F : Vtx → ℕ → Set (Set Vtx))
    (hsmall : ∀ β n, #(F β n) ≤ ℵ_ (n : Ordinal))
    (hlarge : ∀ β n (S : F β n), Order.succ (ℵ_ (n : Ordinal)) < #S.1)
    (hbelow : ∀ β n (S : F β n), S.1 ⊆ Iio β)
    (hguess : ∀ X : Set Vtx, #X = ℵ_ (ω + 1) →
      ∃ β ∈ X, ∃ n : ℕ, ∃ S : F β n, #((S.1 \ X) : Set Vtx) < ℵ_ (n : Ordinal)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  classical
  let G : Schedule := ⟨F, hsmall, hlarge, hbelow⟩
  apply negative_of_schedule (refineSchedule G)
  intro X hX
  obtain ⟨β, hβ, n, S, hS⟩ := hguess X hX
  have hS' : #((S.1 \ X) : Set Vtx) < #((ℵ_ (n : Ordinal) : Cardinal.{0}).ord.ToType) := by
    rw [mk_ord_toType]
    exact hS
  obtain ⟨i, hi⟩ := exists_piece_subset (pieces G β n S) X
    (pieces_spec G β n S).2.2 S.1 (pieces_spec G β n S).1 hS'
  exact ⟨β, hβ, n, ⟨pieces G β n S i, ⟨(S,i), rfl⟩⟩, hi⟩

end Erdos1168.AlmostScheduledStick

#print axioms Erdos1168.AlmostScheduledStick.exists_disjoint_large_pieces
#print axioms Erdos1168.AlmostScheduledStick.exists_piece_subset
#print axioms Erdos1168.AlmostScheduledStick.negative_of_almost_guessing
