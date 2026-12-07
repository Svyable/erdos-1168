module

public import Erdos1218.FilterLocalization

/-! Exact one-step localization reduction at varying finite coordinate depths.
No uniform depth bound is required by the one-step equivalences. -/

@[expose] public section

open Cardinal Ordinal Set Filter
open Erdos1168.FilterLocalization
universe u
namespace Erdos1168.VariableLocalization
variable {I : Type u} (L : Filter I)

/-- The ordinal representative of the finite successor of c at depth d. -/
abbrev Level (c : Cardinal.{u}) (d : ℕ) : Type u :=
  (Erdos1168.FiniteLocalization.up c d).ord.ToType

/-- A coordinate-dependent finite successor depth. -/
abbrev Profile (μ : I → Cardinal.{u}) (depth : I → ℕ) (i : I) : Type u :=
  Level (μ i) (depth i)

/-- At depth zero retain the entire alphabet; otherwise take an initial segment. -/
def Cap {c : Cardinal.{u}} {d : ℕ} (g : Level c d) : Set (Level c d) :=
  {x | d = 0 ∨ x < g}

/-- A family of top-layer bounds, imposing no constraint at depth zero. -/
def HasStepDom (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u}) : Prop :=
  ∃ (A : Type u) (g : A → ∀ i, Profile μ depth i), #A ≤ κ ∧
    ∀ f : (∀ i, Profile μ depth i), ∃ a : A, ∀ᶠ i in L, f i ∈ Cap (g a i)

/-- A common top-layer bound for every family of fewer than κ rows. -/
def SmallStepDom (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A < κ → ∀ f : A → ∀ i, Profile μ depth i,
    ∃ g : ∀ i, Profile μ depth i, ∀ a : A, ∀ᶠ i in L, f a i ∈ Cap (g i)


private theorem level_card (c : Cardinal.{u}) (d : ℕ) :
    #(Level c d) = Erdos1168.FiniteLocalization.up c d := mk_ord_toType _

private theorem level_nonempty (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (d : ℕ) :
    Nonempty (Level c d) := by
  apply mk_ne_zero_iff.mp
  rw [level_card]
  exact (aleph0_pos.trans_le (hc.trans (Erdos1168.FiniteLocalization.le_up _ _))).ne'

private theorem pred_le (c : Cardinal.{u}) (d : ℕ) :
    #(Level c d.pred) ≤ #(Level c d) := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    rw [Nat.pred_succ, level_card, level_card]
    exact Order.le_succ _

private theorem cap_card (c : Cardinal.{u}) (d : ℕ) (g : Level c d) :
    #(Cap g) ≤ #(Level c d.pred) := by
  cases d with
  | zero =>
    have he : Cap g = Set.univ := by
      ext x
      simp [Cap]
    rw [he, mk_univ]
    exact le_rfl
  | succ d =>
    have he : Cap g = Iio g := by
      ext x
      simp [Cap]
    rw [he, Nat.pred_succ, level_card]
    apply Order.lt_succ_iff.mp
    have h := mk_Iio_lt g (by rw [level_card, type_toType])
    rwa [level_card] at h

private theorem cap_bound (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (d : ℕ)
    (S : Set (Level c d)) (hS : #S ≤ c) :
    ∃ g : Level c d, ∀ x ∈ S, x ∈ Cap g := by
  cases d with
  | zero =>
    refine ⟨(level_nonempty c hc 0).some, ?_⟩
    intro x _
    exact Or.inl rfl
  | succ d =>
    have hb : ∃ b : Level c (d+1), ∀ x ∈ S, x < b := by
      by_contra! hn
      have hcof : IsCofinal S := fun a => by
        obtain ⟨x, hx, hax⟩ := hn a
        exact ⟨x, hx, hax⟩
      have h := Order.cof_le hcof
      change Order.cof (Order.succ (Erdos1168.FiniteLocalization.up c d)).ord.ToType ≤ #S at h
      rw [Ordinal.cof_toType, (isRegular_succ (hc.trans (Erdos1168.FiniteLocalization.le_up _ _))).cof_ord] at h
      exact (not_lt_of_ge (h.trans hS))
        ((Erdos1168.FiniteLocalization.le_up _ _).trans_lt (Order.lt_succ _))
    obtain ⟨g, hg⟩ := hb
    exact ⟨g, fun x hx => Or.inr (hg x hx)⟩

/-- Compose a common capture with a common lower-alphabet slalom. -/
private theorem compose_small {X Y : I → Type u}
    (μ : I → Cardinal.{u}) (κ : Cardinal.{u}) (A : Type u) (hA : #A < κ)
    (f : A → ∀ i, X i) (B : ∀ i, Set (X i))
    (hf : ∀ a, ∀ᶠ i in L, f a i ∈ B i)
    (e : ∀ i, B i ↪ Y i) (y0 : ∀ i, Y i)
    (hloc : SmallLoc (L := L) Y μ κ) :
    ∃ T : ∀ i, Set (X i), (∀ i, #(T i) ≤ μ i) ∧
      ∀ a : A, ∀ᶠ i in L, f a i ∈ T i := by
  classical
  let q (a : A) (i : I) : Y i :=
    if h : f a i ∈ B i then e i ⟨f a i, h⟩ else y0 i
  obtain ⟨S, hS, hcap⟩ := hloc A hA q
  let T (i : I) : Set (X i) :=
    {x | ∃ hx : x ∈ B i, e i ⟨x, hx⟩ ∈ S i}
  refine ⟨T, ?_, ?_⟩
  · intro i
    let k (x : T i) : S i := ⟨e i ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
    have hk : Function.Injective k := by
      intro x z h
      apply Subtype.ext
      have hs : (⟨x.1, x.2.choose⟩ : B i) = ⟨z.1, z.2.choose⟩ :=
        (e i).injective (congrArg Subtype.val h)
      exact congrArg (fun y : B i => y.1) hs
    exact (mk_le_of_injective hk).trans (hS i)
  · intro a
    filter_upwards [hf a, hcap a] with i hb hc
    simp only [q, dite_eq_left hb] at hc
    exact ⟨hb, hc⟩

/-- Exact covering reduction: remove one successor at each nonzero coordinate. -/
theorem variable_step_iff (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u})
    (hμ : ∀ i, ℵ₀ ≤ μ i) (hκ : ℵ₀ ≤ κ) :
    HasLoc (L := L) (Profile μ depth) μ κ ↔
      HasLoc (L := L) (Profile μ (fun i => (depth i).pred)) μ κ ∧
        HasStepDom (L := L) μ depth κ := by
  classical
  constructor
  · intro h
    constructor
    · exact restrict_loc (L := L) μ κ
        (fun i => ((Cardinal.le_def _ _).mp (pred_le (μ i) (depth i))).some) h
    · obtain ⟨A, S, hA, hS, hcap⟩ := h
      choose g hg using fun a i => cap_bound (μ i) (hμ i) (depth i) (S a i) (hS a i)
      refine ⟨A, g, hA, ?_⟩
      intro f
      obtain ⟨a, ha⟩ := hcap f
      exact ⟨a, ha.mono (fun i hi => hg a i (f i) hi)⟩
  · rintro ⟨hloc, A, g, hA, hg⟩
    let B (a : A) (i : I) : Set (Profile μ depth i) := Cap (g a i)
    have hB : EventualCover (L := L) B := hg
    have he (a : A) (i : I) :
        #(B a i) ≤ #(Profile μ (fun j => (depth j).pred) i) :=
      cap_card (μ i) (depth i) (g a i)
    exact compose_loc (L := L) μ κ hκ B hA hB
      (fun a i => ((Cardinal.le_def _ _).mp (he a i)).some)
      (fun i => (level_nonempty (μ i) (hμ i) (depth i).pred).some) hloc

/-- Exact bounding reduction, without an infinitude hypothesis on κ. -/
theorem variable_small_step_iff (μ : I → Cardinal.{u}) (depth : I → ℕ) (κ : Cardinal.{u})
    (hμ : ∀ i, ℵ₀ ≤ μ i) :
    SmallLoc (L := L) (Profile μ depth) μ κ ↔
      SmallLoc (L := L) (Profile μ (fun i => (depth i).pred)) μ κ ∧
        SmallStepDom (L := L) μ depth κ := by
  classical
  constructor
  · intro h
    constructor
    · exact restrict_smallLoc (L := L) μ κ
        (fun i => ((Cardinal.le_def _ _).mp (pred_le (μ i) (depth i))).some) h
    · intro A hA f
      obtain ⟨S, hS, hcap⟩ := h A hA f
      choose g hg using fun i => cap_bound (μ i) (hμ i) (depth i) (S i) (hS i)
      exact ⟨g, fun a => (hcap a).mono (fun i hi => hg i (f a i) hi)⟩
  · rintro ⟨hloc, hdom⟩ A hA f
    obtain ⟨g, hg⟩ := hdom A hA f
    let B (i : I) : Set (Profile μ depth i) := Cap (g i)
    have he (i : I) : #(B i) ≤ #(Profile μ (fun j => (depth j).pred) i) :=
      cap_card (μ i) (depth i) (g i)
    exact compose_small (L := L) μ κ A hA f B hg
      (fun i => ((Cardinal.le_def _ _).mp (he i)).some)
      (fun i => (level_nonempty (μ i) (hμ i) (depth i).pred).some) hloc

end Erdos1168.VariableLocalization

#print axioms Erdos1168.VariableLocalization.variable_step_iff
#print axioms Erdos1168.VariableLocalization.variable_small_step_iff
