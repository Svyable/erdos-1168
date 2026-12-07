module

public import Erdos1218.FiniteLocalization
public import Mathlib.Order.Filter.Basic

/-! # Finite-successor localization along arbitrary filters

Both reductions use only coordinatewise cardinal estimates, eventual
monotonicity, and finite intersections of large sets. The index type
and filter are arbitrary, with no countability or cofinality hypothesis.
A proper ideal can be interpreted via its dual filter.
-/

@[expose] public section

open Cardinal Ordinal Set Filter
universe u
namespace Erdos1168.FilterLocalization
variable {I : Type u} (L : Filter I)

/-- Eventual membership in one member of a family of coordinate sets. -/
def EventualCover {X : I → Type u} {A : Type u}
    (F : A → ∀ n, Set (X n)) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n ∈ F a n

/-- A family of slaloms with width μ and cardinality at most κ. -/
def HasLoc (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (F : A → ∀ n, Set (X n)), #A ≤ κ ∧
    (∀ a n, #(F a n) ≤ μ n) ∧ EventualCover (L := L) F

/-- A family strictly dominating every function eventually. -/
def HasDom (X : I → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ n, X n), #A ≤ κ ∧
    ∀ f : (∀ n, X n), ∃ a : A, ∀ᶠ n in L, f n < g a n

/-- Pull a slalom cover back to a smaller alphabet. -/
theorem restrict_loc {X Y : I → Type u} (μ : I → Cardinal.{u})
    (κ : Cardinal.{u}) (e : ∀ n, Y n ↪ X n) (h : HasLoc (L := L) X μ κ) :
    HasLoc (L := L) Y μ κ := by
  obtain ⟨A, F, hA, hsmall, hcov⟩ := h
  let G (a : A) (n : I) : Set (Y n) := {y | e n y ∈ F a n}
  refine ⟨A, G, hA, ?_, ?_⟩
  · intro a n
    have hi : #(G a n) ≤ #(F a n) :=
      mk_le_of_injective (f := fun y : G a n => (⟨e n y.1, y.2⟩ : F a n))
        (fun y z he => Subtype.ext ((e n).injective (congrArg Subtype.val he)))
    exact hi.trans (hsmall a n)
  · intro f
    obtain ⟨a, ha⟩ := hcov (fun n => e n (f n))
    exact ⟨a, ha⟩

/-- If every width-small coordinate set has a strict upper bound,
localization implies ordinary domination. -/
theorem dom_of_loc {X : I → Type u} [∀ n, Preorder (X n)]
    (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hb : ∀ n (S : Set (X n)), #S ≤ μ n → ∃ b : X n, ∀ x ∈ S, x < b)
    (h : HasLoc (L := L) X μ κ) : HasDom (L := L) X κ := by
  classical
  obtain ⟨A, F, hA, hsmall, hcov⟩ := h
  choose g hg using fun a n => hb n (F a n) (hsmall a n)
  refine ⟨A, g, hA, ?_⟩
  intro f
  obtain ⟨a, ha⟩ := hcov f
  exact ⟨a, ha.mono (fun n hn => hg a n (f n) hn)⟩

/-- Composition of eventual covers: first capture a row by a family of
sets which inject into smaller alphabets, then localize its encoded row.
The number of slaloms does not increase beyond an infinite κ. -/
theorem compose_loc {X Y : I → Type u} {A : Type u}
    (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (B : A → ∀ n, Set (X n)) (hA : #A ≤ κ) (hB : EventualCover (L := L) B)
    (e : ∀ a n, B a n ↪ Y n) (y0 : ∀ n, Y n)
    (hY : HasLoc (L := L) Y μ κ) : HasLoc (L := L) X μ κ := by
  classical
  obtain ⟨D, F, hD, hsmall, hcov⟩ := hY
  let G (p : A × D) (n : I) : Set (X n) :=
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
    obtain ⟨a, ha⟩ := hB f
    let g (n : I) : Y n :=
      if h : f n ∈ B a n then e a n ⟨f n, h⟩ else y0 n
    obtain ⟨d, hd⟩ := hcov g
    refine ⟨(a, d), ?_⟩
    filter_upwards [ha, hd] with n hb hf
    simp only [g, dite_eq_left hb] at hf
    exact ⟨hb, hf⟩

abbrev Alph (μ : I → Cardinal.{u}) (d : ℕ) (n : I) : Type u :=
  (Erdos1168.FiniteLocalization.up (μ n) d).ord.ToType

theorem mk_alph (μ : I → Cardinal.{u}) (d : ℕ) (n : I) :
    #(Alph μ d n) = Erdos1168.FiniteLocalization.up (μ n) d := mk_ord_toType _

theorem alph_nonempty (μ : I → Cardinal.{u}) (hμ : ∀ n, ℵ₀ ≤ μ n)
    (d : ℕ) (n : I) : Nonempty (Alph μ d n) := by
  apply mk_ne_zero_iff.mp
  rw [mk_alph]
  exact (aleph0_pos.trans_le ((hμ n).trans (Erdos1168.FiniteLocalization.le_up _ _))).ne'

theorem loc_zero (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) : HasLoc (L := L) (Alph μ 0) μ κ := by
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
    exact ⟨a, Filter.Eventually.of_forall (fun n => mem_univ (f n))⟩

theorem loc_restrict_step (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) (d : ℕ)
    (h : HasLoc (L := L) (Alph μ (d+1)) μ κ) : HasLoc (L := L) (Alph μ d) μ κ := by
  classical
  have he (n : I) : #(Alph μ d n) ≤ #(Alph μ (d+1) n) := by
    rw [mk_alph, mk_alph]
    exact Order.le_succ _
  exact restrict_loc (L := L) μ κ (fun n => ((Cardinal.le_def _ _).mp (he n)).some) h

theorem dom_step_of_loc (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (h : HasLoc (L := L) (Alph μ (d+1)) μ κ) :
    HasDom (L := L) (Alph μ (d+1)) κ := by
  apply dom_of_loc (L := L) μ κ _ h
  intro n S hS
  by_contra! hn
  have hcof : IsCofinal S := fun a => by
    obtain ⟨x, hx, hax⟩ := hn a
    exact ⟨x, hx, hax⟩
  have hc := Order.cof_le hcof
  change Order.cof (Order.succ (Erdos1168.FiniteLocalization.up (μ n) d)).ord.ToType ≤ #S at hc
  rw [Ordinal.cof_toType, (isRegular_succ ((hμ n).trans (Erdos1168.FiniteLocalization.le_up _ _))).cof_ord] at hc
  exact (not_lt_of_ge (hc.trans hS)) ((Erdos1168.FiniteLocalization.le_up _ _).trans_lt (Order.lt_succ _))

theorem loc_succ (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ)
    (hdom : HasDom (L := L) (Alph μ (d+1)) κ)
    (hloc : HasLoc (L := L) (Alph μ d) μ κ) :
    HasLoc (L := L) (Alph μ (d+1)) μ κ := by
  classical
  obtain ⟨A, g, hA, hg⟩ := hdom
  let B (a : A) (n : I) : Set (Alph μ (d+1) n) := Iio (g a n)
  have hB : EventualCover (L := L) B := hg
  have he (a : A) (n : I) : #(B a n) ≤ #(Alph μ d n) := by
    rw [mk_alph]
    apply Order.lt_succ_iff.mp
    have h := mk_Iio_lt (g a n) (by rw [mk_alph, type_toType])
    rwa [mk_alph] at h
  exact compose_loc (L := L) μ κ hκ B hA hB
    (fun a n => ((Cardinal.le_def _ _).mp (he a n)).some)
    (fun n => (alph_nonempty μ hμ d n).some) hloc

/-- Exact finite-successor localization criterion, expressed at every
infinite cardinal bound κ rather than introducing a minimum-cardinal
operator. The d=0 case is the unrestricted full-width slalom. -/
theorem finite_successor_iff (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ) :
    HasLoc (L := L) (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → HasDom (L := L) (Alph μ (j+1)) κ := by
  induction d with
  | zero =>
    constructor
    · intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro _
      exact loc_zero (L := L) μ κ hκ
  | succ d ih =>
    constructor
    · intro h j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact (ih.mp (loc_restrict_step (L := L) μ κ d h)) j hlt
      · subst j
        exact dom_step_of_loc (L := L) μ κ hμ d h
    · intro h
      apply loc_succ (L := L) μ κ hμ hκ d (h d (Nat.lt_succ_self d))
      exact ih.mpr (fun j hj => h j (hj.trans (Nat.lt_succ_self d)))


/-- Every family of fewer than κ rows is eventually captured by one
width-μ slalom; the filter-large set may depend on the row. -/
def SmallLoc (X : I → Type u) (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ S : ∀ n, Set (X n), (∀ n, #(S n) ≤ μ n) ∧
      ∀ a : A, ∀ᶠ n in L, f a n ∈ S n

/-- Every family of fewer than κ rows has a common eventual strict
upper bound; the filter-large set may depend on the row. -/
def SmallDom (X : I → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ g : ∀ n, X n, ∀ a : A, ∀ᶠ n in L, f a n < g n


theorem restrict_smallLoc {X Y : I → Type u} (μ : I → Cardinal.{u})
    (κ : Cardinal.{u}) (e : ∀ n, Y n ↪ X n) (h : SmallLoc (L := L) X μ κ) :
    SmallLoc (L := L) Y μ κ := by
  intro A hA f
  obtain ⟨S, hS, hcap⟩ := h A hA (fun a n => e n (f a n))
  let T (n : I) : Set (Y n) := {y | e n y ∈ S n}
  refine ⟨T, ?_, ?_⟩
  · intro n
    have hi : #(T n) ≤ #(S n) :=
      mk_le_of_injective (f := fun y : T n => (⟨e n y.1, y.2⟩ : S n))
        (fun y z he => Subtype.ext ((e n).injective (congrArg Subtype.val he)))
    exact hi.trans (hS n)
  · intro a
    exact hcap a

theorem smallLoc_restrict_step (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) (d : ℕ)
    (h : SmallLoc (L := L) (Alph μ (d+1)) μ κ) : SmallLoc (L := L) (Alph μ d) μ κ := by
  classical
  have he (n : I) : #(Alph μ d n) ≤ #(Alph μ (d+1) n) := by
    rw [mk_alph, mk_alph]
    exact Order.le_succ _
  exact restrict_smallLoc (L := L) μ κ (fun n => ((Cardinal.le_def _ _).mp (he n)).some) h

theorem smallDom_step_of_smallLoc (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (h : SmallLoc (L := L) (Alph μ (d+1)) μ κ) :
    SmallDom (L := L) (Alph μ (d+1)) κ := by
  classical
  intro A hA f
  obtain ⟨S, hS, hcap⟩ := h A hA f
  have hb (n : I) : ∃ b : Alph μ (d+1) n, ∀ x ∈ S n, x < b := by
    by_contra! hn
    have hcof : IsCofinal (S n) := fun a => by
      obtain ⟨x, hx, hax⟩ := hn a
      exact ⟨x, hx, hax⟩
    have hc := Order.cof_le hcof
    change Order.cof (Order.succ (Erdos1168.FiniteLocalization.up (μ n) d)).ord.ToType ≤ #(S n) at hc
    rw [Ordinal.cof_toType, (isRegular_succ ((hμ n).trans (Erdos1168.FiniteLocalization.le_up _ _))).cof_ord] at hc
    exact (not_lt_of_ge (hc.trans (hS n))) ((Erdos1168.FiniteLocalization.le_up _ _).trans_lt (Order.lt_succ _))
  choose g hg using hb
  refine ⟨g, ?_⟩
  intro a
  exact (hcap a).mono (fun n hn => hg n (f a n) hn)

theorem smallLoc_succ (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (hdom : SmallDom (L := L) (Alph μ (d+1)) κ) (hloc : SmallLoc (L := L) (Alph μ d) μ κ) :
    SmallLoc (L := L) (Alph μ (d+1)) μ κ := by
  classical
  intro A hA f
  obtain ⟨g, hg⟩ := hdom A hA f
  let B (n : I) : Set (Alph μ (d+1) n) := Iio (g n)
  have he (n : I) : #(B n) ≤ #(Alph μ d n) := by
    rw [mk_alph]
    apply Order.lt_succ_iff.mp
    have h := mk_Iio_lt (g n) (by rw [mk_alph, type_toType])
    rwa [mk_alph] at h
  let e (n : I) : B n ↪ Alph μ d n := ((Cardinal.le_def _ _).mp (he n)).some
  let y0 (n : I) : Alph μ d n := (alph_nonempty μ hμ d n).some
  let q (a : A) (n : I) : Alph μ d n :=
    if h : f a n ∈ B n then e n ⟨f a n, h⟩ else y0 n
  obtain ⟨S, hS, hcap⟩ := hloc A hA q
  let T (n : I) : Set (Alph μ (d+1) n) :=
    {x | ∃ hx : x ∈ B n, e n ⟨x, hx⟩ ∈ S n}
  refine ⟨T, ?_, ?_⟩
  · intro n
    let k (x : T n) : S n := ⟨e n ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
    have hk : Function.Injective k := by
      intro x z h
      apply Subtype.ext
      have hs : (⟨x.1, x.2.choose⟩ : B n) = ⟨z.1, z.2.choose⟩ :=
        (e n).injective (congrArg Subtype.val h)
      exact congrArg (fun y : B n => y.1) hs
    exact (mk_le_of_injective hk).trans (hS n)
  · intro a
    filter_upwards [hg a, hcap a] with n hn hf
    have hb : f a n ∈ B n := hn
    simp only [q, dite_eq_left hb] at hf
    exact ⟨hb, hf⟩

/-- The exact bounding-side criterion at every cardinal bound κ. -/
theorem finite_successor_small_iff (μ : I → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ) :
    SmallLoc (L := L) (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → SmallDom (L := L) (Alph μ (j+1)) κ := by
  induction d with
  | zero =>
    constructor
    · intro _ j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro _ A _ f
      refine ⟨fun _ => univ, ?_, ?_⟩
      · intro n
        rw [mk_univ, mk_alph]
        exact le_rfl
      · intro a
        exact Filter.Eventually.of_forall (fun n => mem_univ (f a n))
  | succ d ih =>
    constructor
    · intro h j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact (ih.mp (smallLoc_restrict_step (L := L) μ κ d h)) j hlt
      · subst j
        exact smallDom_step_of_smallLoc (L := L) μ κ hμ d h
    · intro h
      apply smallLoc_succ (L := L) μ κ hμ d (h d (Nat.lt_succ_self d))
      exact ih.mpr (fun j hj => h j (hj.trans (Nat.lt_succ_self d)))


end Erdos1168.FilterLocalization

#print axioms Erdos1168.FilterLocalization.finite_successor_iff
#print axioms Erdos1168.FilterLocalization.finite_successor_small_iff
