module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Engelking–Karłowicz families and the Knaster pigeonhole (Lemma K)

Combinatorial core of Observation B in `research/RESIDUAL-CASE-MAP.md`.

* `exists_universal_family`: if the index set `I` injects into `σ → Bool` with
  `#σ ≤ 2^ν` (for example `σ = ν⁺`), then at most `2^ν` total binary maps on `I`
  extend every partial binary map whose domain has size at most `ν`.
  This is the Engelking–Karłowicz construction (1965), in the form written in
  PR #14 §2; no novelty is claimed.
* `knaster_pigeonhole`: if moreover `2^ν < κ` with `κ` regular, then among any
  `κ` such partial maps there are `κ` extended by one total map, so they are
  pairwise compatible.

Applied to the partial functions that are conditions of `Add(μ, Θ)` for regular
`μ ≤ ν⁺`, this is the `κ`-Knaster property used in Observation B. No forcing
semantics are formalized here: the preservation of a ground witness by a
`κ`-Knaster forcing remains a paper argument.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.EngelkingKarlowicz

variable {I σ : Type u}

/-- The domain of a partial binary map. -/
def dom (p : I → Option Bool) : Set I := {i | (p i).isSome}

/-- `t` extends the partial map `p`. -/
def Extends (t : I → Bool) (p : I → Option Bool) : Prop :=
  ∀ i b, p i = some b → t i = b

/-- Two partial maps agree wherever both are defined. -/
def Compatible (p q : I → Option Bool) : Prop :=
  ∀ i b c, p i = some b → q i = some c → b = c

/-- Subsets of `σ` of size at most `ν`. -/
abbrev Small (ν : Cardinal.{u}) (σ : Type u) := {T : Set σ // #T ≤ ν}

/-- The trace of a label on a small set, as a small set. -/
def trace (e : I → σ → Bool) {ν : Cardinal.{u}} (S : Small ν σ) (i : I) : Small ν σ :=
  ⟨{x | x ∈ S.1 ∧ e i x = true}, (mk_le_mk_of_subset fun _ hx => hx.1).trans S.2⟩

/-- Codes: a small separating set and a small graph of trace values. -/
abbrev Code (ν : Cardinal.{u}) (σ : Type u) :=
  Small ν σ × {H : Set (Small ν σ × Bool) // #H ≤ ν}

/-- Decode a code as a total map: look up the trace of the label on the separating set. -/
noncomputable def decode (e : I → σ → Bool) {ν : Cardinal.{u}} (c : Code ν σ) :
    I → Bool := fun i => by
  classical
  exact decide ((trace e c.1 i, true) ∈ c.2.1)

theorem two_power_ge (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν) : ℵ₀ ≤ (2 : Cardinal.{u}) ^ ν :=
  hν.trans (cantor ν).le

theorem pow_self_eq (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν) :
    ((2 : Cardinal.{u}) ^ ν) ^ ν = 2 ^ ν := by
  rw [← power_mul, mul_eq_self hν]

theorem mk_small_le (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν) {α : Type u} (hα : #α ≤ 2 ^ ν) :
    #{T : Set α // #T ≤ ν} ≤ 2 ^ ν := by
  refine (mk_bounded_set_le α ν).trans ?_
  have hmax : max #α ℵ₀ ≤ 2 ^ ν := max_le hα (two_power_ge ν hν)
  calc max #α ℵ₀ ^ ν ≤ ((2 : Cardinal.{u}) ^ ν) ^ ν := power_le_power_right hmax
    _ = 2 ^ ν := pow_self_eq ν hν

theorem mk_code_le (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (hσ : #σ ≤ 2 ^ ν) :
    #(Code ν σ) ≤ 2 ^ ν := by
  have h2 := two_power_ge ν hν
  have hS : #(Small ν σ) ≤ 2 ^ ν := mk_small_le ν hν hσ
  have hSB : #(Small ν σ × Bool) ≤ 2 ^ ν := by
    simp only [mk_prod, lift_uzero, mk_fintype, Fintype.card_bool, Nat.cast_ofNat, lift_ofNat]
    calc #(Small ν σ) * 2 ≤ 2 ^ ν * 2 ^ ν := by
          gcongr
          exact (natCast_lt_aleph0 (n := 2)).le.trans h2
      _ = 2 ^ ν := mul_eq_self h2
  have hH := mk_small_le ν hν hSB
  rw [mk_prod, lift_id, lift_id]
  calc #(Small ν σ) * #{H : Set (Small ν σ × Bool) // #H ≤ ν} ≤ 2 ^ ν * 2 ^ ν := by
        gcongr
    _ = 2 ^ ν := mul_eq_self h2

/-- **Engelking–Karłowicz.** If labels `e : I → (σ → Bool)` are injective and
`#σ ≤ 2^ν`, some family of at most `2^ν` total maps extends every partial map
with domain of size at most `ν`. -/
theorem exists_universal_family (ν : Cardinal.{u}) (hν : ℵ₀ ≤ ν)
    (e : I → σ → Bool) (he : Function.Injective e) (hσ : #σ ≤ 2 ^ ν) :
    ∃ F : Set (I → Bool), #F ≤ 2 ^ ν ∧
      ∀ p : I → Option Bool, #(dom p) ≤ ν → ∃ t ∈ F, Extends t p := by
  classical
  refine ⟨range (decode e (ν := ν)), mk_range_le.trans (mk_code_le ν hν hσ), ?_⟩
  intro p hp
  -- separating coordinates for pairs of domain points with distinct labels
  let T := {q : dom p × dom p // ∃ x, e q.1.1 x ≠ e q.2.1 x}
  let w : T → σ := fun q => q.2.choose
  have hT : #T ≤ ν := by
    refine (mk_subtype_le _).trans ?_
    calc #(dom p) * #(dom p) ≤ ν * ν := mul_le_mul' hp hp
      _ = ν := mul_eq_self hν
  let S : Small ν σ := ⟨range w, mk_range_le.trans hT⟩
  have htrace : ∀ i j : I, (hi : i ∈ dom p) → (hj : j ∈ dom p) →
      trace e S i = trace e S j → i = j := by
    intro i j hi hj hij
    by_contra hne
    have hx : ∃ x, e i x ≠ e j x := by
      by_contra hall
      push Not at hall
      exact hne (he (funext hall))
    let q : T := ⟨(⟨i, hi⟩, ⟨j, hj⟩), hx⟩
    have hspec : e i (w q) ≠ e j (w q) := q.2.choose_spec
    have hmem : w q ∈ S.1 := ⟨q, rfl⟩
    have hset := congrArg Subtype.val hij
    have key : (w q ∈ S.1 ∧ e i (w q) = true) ↔ (w q ∈ S.1 ∧ e j (w q) = true) := by
      have := congrArg (fun A : Set σ => w q ∈ A) hset
      simpa [trace] using this
    cases hei : e i (w q) <;> cases hej : e j (w q) <;> simp_all
  let H : Set (Small ν σ × Bool) :=
    range (fun d : dom p => (trace e S d.1, (p d.1).get d.2))
  have hH : #H ≤ ν := mk_range_le.trans hp
  refine ⟨decode e (S, ⟨H, hH⟩), ⟨_, rfl⟩, ?_⟩
  intro i b hib
  have hi : i ∈ dom p := by simp [dom, hib]
  cases b with
  | true =>
    simp only [decode, decide_eq_true_eq]
    exact ⟨⟨i, hi⟩, by simp [hib]⟩
  | false =>
    simp only [decode, decide_eq_false_iff_not]
    rintro ⟨d, hd⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hd
    have hdi : d.1 = i := htrace d.1 i d.2 hi h1
    have : (p d.1).get d.2 = false := by
      have hpd : p d.1 = some false := hdi ▸ hib
      simp [hpd]
    rw [this] at h2
    exact Bool.false_ne_true h2

/-- **Lemma K (Knaster pigeonhole).** With `κ` regular and `2^ν < κ`, any `κ`
partial maps with domains of size at most `ν` contain `κ` of them extended by a
single total map. -/
theorem knaster_pigeonhole (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (hκ : κ.IsRegular)
    (hlt : (2 : Cardinal.{u}) ^ ν < κ)
    (e : I → σ → Bool) (he : Function.Injective e) (hσ : #σ ≤ 2 ^ ν)
    {A : Type u} (hA : κ ≤ #A) (p : A → I → Option Bool) (hp : ∀ a, #(dom (p a)) ≤ ν) :
    ∃ t : I → Bool, ∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, Extends t (p a) := by
  classical
  obtain ⟨F, hF, huniv⟩ := exists_universal_family ν hν e he hσ
  choose f hfF hfext using fun a => huniv (p a) (hp a)
  let g : A → F := fun a => ⟨f a, hfF a⟩
  have hcof : #F < κ.ord.cof := by rw [hκ.cof_ord]; exact hF.trans_lt hlt
  obtain ⟨t, ht⟩ := infinite_pigeonhole_card g κ hA hκ.aleph0_le hcof
  refine ⟨t.1, g ⁻¹' {t}, ht, ?_⟩
  intro a ha
  have : g a = t := ha
  have hfa : f a = t.1 := congrArg Subtype.val this
  exact hfa ▸ hfext a

/-- Consequently those `κ` partial maps are pairwise compatible: the
`κ`-Knaster property for conditions of size at most `ν`. -/
theorem knaster (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (hκ : κ.IsRegular)
    (hlt : (2 : Cardinal.{u}) ^ ν < κ)
    (e : I → σ → Bool) (he : Function.Injective e) (hσ : #σ ≤ 2 ^ ν)
    {A : Type u} (hA : κ ≤ #A) (p : A → I → Option Bool) (hp : ∀ a, #(dom (p a)) ≤ ν) :
    ∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, Compatible (p a) (p b) := by
  obtain ⟨t, B, hB, hext⟩ := knaster_pigeonhole ν κ hν hκ hlt e he hσ hA p hp
  refine ⟨B, hB, fun a ha b hb i x y hx hy => ?_⟩
  rw [← hext a ha i x hx, ← hext b hb i y hy]

/-- Cardinal form of Lemma K: if `#I ≤ 2^(ν⁺)`, `2^ν < κ` and `κ` is regular, any `κ`
partial binary maps on `I` with domains of size at most `ν` contain `κ` pairwise
compatible ones. (Conditions of `Add(μ, Θ)` with `μ ≤ ν⁺` regular, restricted to the
at most `κ` coordinates they use, are such maps.) -/
theorem knaster_of_card (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν) (hκ : κ.IsRegular)
    (hlt : (2 : Cardinal.{u}) ^ ν < κ) (hI : #I ≤ 2 ^ Order.succ ν)
    {A : Type u} (hA : κ ≤ #A) (p : A → I → Option Bool) (hp : ∀ a, #(dom (p a)) ≤ ν) :
    ∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, Compatible (p a) (p b) := by
  let σ := (Order.succ ν).ord.ToType
  have hσ : #σ ≤ 2 ^ ν := by
    rw [mk_ord_toType]
    exact Order.succ_le_of_lt (cantor ν)
  have harrow : #(σ → Bool) = 2 ^ Order.succ ν := by
    simp [σ]
  obtain ⟨emb⟩ := (le_def I (σ → Bool)).mp (harrow ▸ hI)
  exact knaster ν κ hν hκ hlt emb emb.injective hσ hA p hp

end Erdos1168.EngelkingKarlowicz

#print axioms Erdos1168.EngelkingKarlowicz.exists_universal_family
#print axioms Erdos1168.EngelkingKarlowicz.knaster_pigeonhole
#print axioms Erdos1168.EngelkingKarlowicz.knaster
#print axioms Erdos1168.EngelkingKarlowicz.knaster_of_card
