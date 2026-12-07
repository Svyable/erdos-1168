module

public import Erdos1218.FiniteLocalization

/-! # Dual finite-successor localization
The bounding-side counterpart of the covering-side reduction. No assumption
on the family-size bound κ is needed: the recursion uses one common bound
and one slalom, rather than a cardinal product of families. -/

@[expose] public section

open Cardinal Ordinal Set
universe u
namespace Erdos1168.FiniteLocalization

/-- Every family of fewer than κ rows is eventually captured by one
width-μ slalom; the finite exception may depend on the row. -/
def SmallLoc (X : ℕ → Type u) (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ S : ∀ n, Set (X n), (∀ n, #(S n) ≤ μ n) ∧
      ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, f a n ∈ S n

/-- Every family of fewer than κ rows has a common eventual strict
upper bound; the finite exception may depend on the row. -/
def SmallDom (X : ℕ → Type u) [∀ n, Preorder (X n)] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ n, X n,
    ∃ g : ∀ n, X n, ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, f a n < g n


theorem restrict_smallLoc {X Y : ℕ → Type u} (μ : ℕ → Cardinal.{u})
    (κ : Cardinal.{u}) (e : ∀ n, Y n ↪ X n) (h : SmallLoc X μ κ) :
    SmallLoc Y μ κ := by
  intro A hA f
  obtain ⟨S, hS, hcap⟩ := h A hA (fun a n => e n (f a n))
  let T (n : ℕ) : Set (Y n) := {y | e n y ∈ S n}
  refine ⟨T, ?_, ?_⟩
  · intro n
    have hi : #(T n) ≤ #(S n) :=
      mk_le_of_injective (f := fun y : T n => (⟨e n y.1, y.2⟩ : S n))
        (fun y z he => Subtype.ext ((e n).injective (congrArg Subtype.val he)))
    exact hi.trans (hS n)
  · intro a
    obtain ⟨N, hN⟩ := hcap a
    exact ⟨N, fun n hn => hN n hn⟩

theorem smallLoc_restrict_step (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u}) (d : ℕ)
    (h : SmallLoc (Alph μ (d+1)) μ κ) : SmallLoc (Alph μ d) μ κ := by
  classical
  have he (n : ℕ) : #(Alph μ d n) ≤ #(Alph μ (d+1) n) := by
    rw [mk_alph, mk_alph]
    exact Order.le_succ _
  exact restrict_smallLoc μ κ (fun n => ((Cardinal.le_def _ _).mp (he n)).some) h

theorem smallDom_step_of_smallLoc (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (h : SmallLoc (Alph μ (d+1)) μ κ) :
    SmallDom (Alph μ (d+1)) κ := by
  classical
  intro A hA f
  obtain ⟨S, hS, hcap⟩ := h A hA f
  have hb (n : ℕ) : ∃ b : Alph μ (d+1) n, ∀ x ∈ S n, x < b := by
    by_contra! hn
    have hcof : IsCofinal (S n) := fun a => by
      obtain ⟨x, hx, hax⟩ := hn a
      exact ⟨x, hx, hax⟩
    have hc := Order.cof_le hcof
    change Order.cof (Order.succ (up (μ n) d)).ord.ToType ≤ #(S n) at hc
    rw [Ordinal.cof_toType, (isRegular_succ ((hμ n).trans (le_up _ _))).cof_ord] at hc
    exact (not_lt_of_ge (hc.trans (hS n))) ((le_up _ _).trans_lt (Order.lt_succ _))
  choose g hg using hb
  refine ⟨g, ?_⟩
  intro a
  obtain ⟨N, hN⟩ := hcap a
  exact ⟨N, fun n hn => hg n (f a n) (hN n hn)⟩

theorem smallLoc_succ (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ)
    (hdom : SmallDom (Alph μ (d+1)) κ) (hloc : SmallLoc (Alph μ d) μ κ) :
    SmallLoc (Alph μ (d+1)) μ κ := by
  classical
  intro A hA f
  obtain ⟨g, hg⟩ := hdom A hA f
  let B (n : ℕ) : Set (Alph μ (d+1) n) := Iio (g n)
  have he (n : ℕ) : #(B n) ≤ #(Alph μ d n) := by
    rw [mk_alph]
    apply Order.lt_succ_iff.mp
    have h := mk_Iio_lt (g n) (by rw [mk_alph, type_toType])
    rwa [mk_alph] at h
  let e (n : ℕ) : B n ↪ Alph μ d n := ((Cardinal.le_def _ _).mp (he n)).some
  let y0 (n : ℕ) : Alph μ d n := (alph_nonempty μ hμ d n).some
  let q (a : A) (n : ℕ) : Alph μ d n :=
    if h : f a n ∈ B n then e n ⟨f a n, h⟩ else y0 n
  obtain ⟨S, hS, hcap⟩ := hloc A hA q
  let T (n : ℕ) : Set (Alph μ (d+1) n) :=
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
    obtain ⟨N, hN⟩ := hg a
    obtain ⟨M, hM⟩ := hcap a
    refine ⟨max N M, ?_⟩
    intro n hn
    have hb : f a n ∈ B n := hN n ((le_max_left N M).trans hn)
    have hf := hM n ((le_max_right N M).trans hn)
    simp only [q, dite_eq_left hb] at hf
    exact ⟨hb, hf⟩

/-- The exact bounding-side criterion at every cardinal bound κ. -/
theorem finite_successor_small_iff (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (d : ℕ) :
    SmallLoc (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → SmallDom (Alph μ (j+1)) κ := by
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
        exact ⟨0, fun n _ => mem_univ (f a n)⟩
  | succ d ih =>
    constructor
    · intro h j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact (ih.mp (smallLoc_restrict_step μ κ d h)) j hlt
      · subst j
        exact smallDom_step_of_smallLoc μ κ hμ d h
    · intro h
      apply smallLoc_succ μ κ hμ d (h d (Nat.lt_succ_self d))
      exact ih.mpr (fun j hj => h j (hj.trans (Nat.lt_succ_self d)))

end Erdos1168.FiniteLocalization

#print axioms Erdos1168.FiniteLocalization.finite_successor_small_iff
