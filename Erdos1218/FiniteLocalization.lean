module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Localization at a finite successor distance

For a sequence of infinite cardinals μ(n), a fixed finite successor gap
d, and an infinite cardinal κ, a κ-sized width-μ slalom cover of the
product of μ(n)^(+d) exists iff all d intermediate successor products
have eventual domination families of size at most κ.

The proof uses only elementary cardinal arithmetic, regularity of
successor cardinals, and pullbacks along injections of bounded initial
segments. It does not assume GCH, PCF, or that μ(n) is increasing.
-/

@[expose] public section

open Cardinal Ordinal Set

universe u

namespace Erdos1168.FiniteLocalization

/-- Eventual membership in one member of a family of coordinate sets. -/
def EventualCover {X : ℕ → Type u} {A : Type u}
    (F : A → ∀ n, Set (X n)) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∃ N : ℕ, ∀ n ≥ N, f n ∈ F a n

/-- A family of slaloms with width μ and cardinality at most κ. -/
def HasLoc (X : ℕ → Type u) (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (F : A → ∀ n, Set (X n)), #A ≤ κ ∧
    (∀ a n, #(F a n) ≤ μ n) ∧ EventualCover F

/-- A family strictly dominating every function eventually. -/
def HasDom (X : ℕ → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ n, X n), #A ≤ κ ∧
    ∀ f : (∀ n, X n), ∃ a : A, ∃ N : ℕ, ∀ n ≥ N, f n < g a n

/-- Pull a slalom cover back to a smaller alphabet. -/
theorem restrict_loc {X Y : ℕ → Type u} (μ : ℕ → Cardinal.{u})
    (κ : Cardinal.{u}) (e : ∀ n, Y n ↪ X n) (h : HasLoc X μ κ) :
    HasLoc Y μ κ := by
  obtain ⟨A, F, hA, hsmall, hcov⟩ := h
  let G (a : A) (n : ℕ) : Set (Y n) := {y | e n y ∈ F a n}
  refine ⟨A, G, hA, ?_, ?_⟩
  · intro a n
    have hi : #(G a n) ≤ #(F a n) :=
      mk_le_of_injective (f := fun y : G a n => (⟨e n y.1, y.2⟩ : F a n))
        (fun y z he => Subtype.ext ((e n).injective (congrArg Subtype.val he)))
    exact hi.trans (hsmall a n)
  · intro f
    obtain ⟨a, N, hN⟩ := hcov (fun n => e n (f n))
    exact ⟨a, N, fun n hn => hN n hn⟩

/-- If every width-small coordinate set has a strict upper bound,
localization implies ordinary domination. -/
theorem dom_of_loc {X : ℕ → Type u} [∀ n, Preorder (X n)]
    (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hb : ∀ n (S : Set (X n)), #S ≤ μ n → ∃ b : X n, ∀ x ∈ S, x < b)
    (h : HasLoc X μ κ) : HasDom X κ := by
  classical
  obtain ⟨A, F, hA, hsmall, hcov⟩ := h
  choose g hg using fun a n => hb n (F a n) (hsmall a n)
  refine ⟨A, g, hA, ?_⟩
  intro f
  obtain ⟨a, N, hN⟩ := hcov f
  exact ⟨a, N, fun n hn => hg a n (f n) (hN n hn)⟩

/-- Composition of eventual covers: first capture a row by a family of
sets which inject into smaller alphabets, then localize its encoded row.
The number of slaloms does not increase beyond an infinite κ. -/
theorem compose_loc {X Y : ℕ → Type u} {A : Type u}
    (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (B : A → ∀ n, Set (X n)) (hA : #A ≤ κ) (hB : EventualCover B)
    (e : ∀ a n, B a n ↪ Y n) (y0 : ∀ n, Y n)
    (hY : HasLoc Y μ κ) : HasLoc X μ κ := by
  classical
  obtain ⟨D, F, hD, hsmall, hcov⟩ := hY
  let G (p : A × D) (n : ℕ) : Set (X n) :=
    {x | ∃ hx : x ∈ B p.1 n, e p.1 n ⟨x, hx⟩ ∈ F p.2 n}
  refine ⟨A × D, G, ?_, ?_, ?_⟩
  · simp only [mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hA hD).trans (mul_eq_self hκ).le
  · intro p n
    let k (x : G p n) : F p.2 n :=
      ⟨e p.1 n ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
    have hk : Function.Injective k := by
      intro x z he
      apply Subtype.ext
      have hsub : (⟨x.1, x.2.choose⟩ : B p.1 n) = ⟨z.1, z.2.choose⟩ :=
        (e p.1 n).injective (congrArg Subtype.val he)
      exact congrArg (fun y : B p.1 n => y.1) hsub
    exact (mk_le_of_injective hk).trans (hsmall p.2 n)
  · intro f
    obtain ⟨a, N, hN⟩ := hB f
    let g (n : ℕ) : Y n :=
      if h : f n ∈ B a n then e a n ⟨f n, h⟩ else y0 n
    obtain ⟨d, M, hM⟩ := hcov g
    refine ⟨(a, d), max N M, ?_⟩
    intro n hn
    have hb := hN n ((le_max_left N M).trans hn)
    have hf := hM n ((le_max_right N M).trans hn)
    simp only [g, dite_eq_left hb] at hf
    exact ⟨hb, hf⟩

noncomputable def up (c : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => c
  | d + 1 => Order.succ (up c d)

theorem le_up (c : Cardinal.{u}) (d : ℕ) : c ≤ up c d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (Order.le_succ _)

abbrev Alph (μ : ℕ → Cardinal.{u}) (d : ℕ) (n : ℕ) : Type u :=
  (up (μ n) d).ord.ToType

theorem mk_alph (μ : ℕ → Cardinal.{u}) (d n : ℕ) :
    #(Alph μ d n) = up (μ n) d := mk_ord_toType _

theorem alph_nonempty (μ : ℕ → Cardinal.{u}) (hμ : ∀ n, ℵ₀ ≤ μ n)
    (d n : ℕ) : Nonempty (Alph μ d n) := by
  apply mk_ne_zero_iff.mp
  rw [mk_alph]
  exact (aleph0_pos.trans_le ((hμ n).trans (le_up _ _))).ne'

theorem loc_zero (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) : HasLoc (Alph μ 0) μ κ := by
  have hne : Nonempty κ.ord.ToType := by
    apply mk_ne_zero_iff.mp
    rw [mk_ord_toType]
    exact (aleph0_pos.trans_le hκ).ne'
  obtain ⟨a⟩ := hne
  refine ⟨κ.ord.ToType, fun _ _ => univ, (mk_ord_toType κ).le, ?_, ?_⟩
  · intro b n
    rw [mk_univ, mk_alph]
    exact le_rfl
  · intro f
    exact ⟨a, 0, fun n _ => mem_univ (f n)⟩

theorem loc_restrict_step (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) (d : ℕ)
    (h : HasLoc (Alph μ (d+1)) μ κ) : HasLoc (Alph μ d) μ κ := by
  classical
  have he (n : ℕ) : #(Alph μ d n) ≤ #(Alph μ (d+1) n) := by
    rw [mk_alph, mk_alph]
    exact Order.le_succ _
  exact restrict_loc μ κ (fun n => ((Cardinal.le_def _ _).mp (he n)).some) h

theorem dom_step_of_loc (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (h : HasLoc (Alph μ (d+1)) μ κ) :
    HasDom (Alph μ (d+1)) κ := by
  apply dom_of_loc μ κ _ h
  intro n S hS
  by_contra! hn
  have hcof : IsCofinal S := fun a => by
    obtain ⟨x, hx, hax⟩ := hn a
    exact ⟨x, hx, hax⟩
  have hc := Order.cof_le hcof
  change Order.cof (Order.succ (up (μ n) d)).ord.ToType ≤ #S at hc
  rw [Ordinal.cof_toType, (isRegular_succ ((hμ n).trans (le_up _ _))).cof_ord] at hc
  exact (not_lt_of_ge (hc.trans hS)) ((le_up _ _).trans_lt (Order.lt_succ _))

theorem loc_succ (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ)
    (hdom : HasDom (Alph μ (d+1)) κ)
    (hloc : HasLoc (Alph μ d) μ κ) :
    HasLoc (Alph μ (d+1)) μ κ := by
  classical
  obtain ⟨A, g, hA, hg⟩ := hdom
  let B (a : A) (n : ℕ) : Set (Alph μ (d+1) n) := Iio (g a n)
  have hB : EventualCover B := hg
  have he (a : A) (n : ℕ) : #(B a n) ≤ #(Alph μ d n) := by
    rw [mk_alph]
    apply Order.lt_succ_iff.mp
    have h := mk_Iio_lt (g a n) (by rw [mk_alph, type_toType])
    rwa [mk_alph] at h
  exact compose_loc μ κ hκ B hA hB
    (fun a n => ((Cardinal.le_def _ _).mp (he a n)).some)
    (fun n => (alph_nonempty μ hμ d n).some) hloc

/-- Exact finite-successor localization criterion, expressed at every
infinite cardinal bound κ rather than introducing a minimum-cardinal
operator. The d=0 case is the unrestricted full-width slalom. -/
theorem finite_successor_iff (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ) :
    HasLoc (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → HasDom (Alph μ (j+1)) κ := by
  induction d with
  | zero =>
    constructor
    · intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro _
      exact loc_zero μ κ hκ
  | succ d ih =>
    constructor
    · intro h j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact (ih.mp (loc_restrict_step μ κ d h)) j hlt
      · subst j
        exact dom_step_of_loc μ κ hμ d h
    · intro h
      apply loc_succ μ κ hμ hκ d (h d (Nat.lt_succ_self d))
      exact ih.mpr (fun j hj => h j (hj.trans (Nat.lt_succ_self d)))

end Erdos1168.FiniteLocalization

#print axioms Erdos1168.FiniteLocalization.compose_loc
#print axioms Erdos1168.FiniteLocalization.finite_successor_iff
