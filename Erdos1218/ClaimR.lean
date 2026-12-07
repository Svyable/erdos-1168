module

public import Erdos1218.FCDefs
public import Erdos1218.TreeProduct
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Claim R: `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_ω)²` from infinitely many local witnesses

Formalizes Claim R of `research/GENERIC-TREE-OMEGA2.md` §4 (Svyable/erdos-1168, branch
`research/residual-case-audit`). `LocalWitness κ μ` says `κ ↛ (μ, (3)_ω)²`: some colouring of
pairs from `κ` with colours in `ℕ` has no positive monochromatic triangle and every
`0`-homogeneous set has fewer than `μ` elements.

**Claim R** (`claimR`). If `2 ^ ℵ₀ < ℵ_ω`, `1 ≤ m`, and `LocalWitness ℵ_n ℵ_m` holds for
infinitely many `n`, then `¬ CardinalCountableColorRamsey ℵ_(ω+1)`.

This is a conditional, local sufficient condition for the negative relation at `ℵ_{ω+1}`.
It is **not** a solution of Erdős 1168: whether its hypothesis can hold together with
`2 ^ ℵ₀ < ℵ_ω` (it forces `2 ^ ℵ_{m-1} > ℵ_ω`, paper "R-limit") is open.

Ingredients.
* `Erdos1218/TreeProduct.lean`: the first-difference colouring of branches through
  `∏ₖ X k` has no positive triangle, and its `0`-homogeneous sets have size
  `≤ (λ + 1) ^ ℵ₀` when the local `0`-homogeneous sets have size `≤ λ`.
* `aleph_add_one_power_aleph0_le`: Hausdorff's formula in the form
  `ℵ_(o+1) ^ ℵ₀ ≤ ℵ_(o+1) * ℵ_o ^ ℵ₀`, so `ℵ_n ^ ℵ₀ < ℵ_ω` for all `n` when `2 ^ ℵ₀ < ℵ_ω`.
* König's inequality (`Cardinal.sum_lt_prod`): `ℵ_ω < ∏ₖ ℵ_(n k)` when `k < n k`, so there are
  `ℵ_{ω+1}` distinct branches.

AI-assisted development. No novelty is claimed.
-/

@[expose] public section

open Cardinal Ordinal Set

universe u

namespace Erdos1168.ClaimR

open Erdos1168.TreeProduct

/-- `LocalWitness κ μ` is the negative partition relation `κ ↛ (μ, (3)_ω)²`. -/
def LocalWitness (κ μ : Cardinal.{u}) : Prop :=
  ∃ col : Sym2 κ.ord.ToType → ℕ,
    (∀ A : Set κ.ord.ToType, IsZeroHom col A → #A < μ) ∧ NoPosTriangle col

/-- Sanity check: `LocalWitness κ κ` is exactly the failure of
`CardinalCountableColorRamsey κ`. -/
theorem localWitness_self_iff (κ : Cardinal.{u}) :
    LocalWitness κ κ ↔ ¬ CardinalCountableColorRamsey κ := by
  constructor
  · rintro ⟨col, hA, htri⟩ h
    rcases h col with ⟨A, hA0, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩
    · exact (hA A hA0).ne hcard
    · exact htri n x y z hxy hxz hyz h1 h2 h3
  · intro h
    unfold CardinalCountableColorRamsey at h
    push Not at h
    obtain ⟨col, hA, htri⟩ := h
    refine ⟨col, fun A hA0 => ?_, fun n x y z hxy hxz hyz h1 h2 h3 => ?_⟩
    · exact lt_of_le_of_ne ((mk_set_le A).trans (mk_ord_toType κ).le) (hA A hA0)
    · exact htri n x y z hxy hxz hyz h1 h2 h3

/-- **Hausdorff's formula** (inequality form, exponent `ℵ₀`):
`ℵ_(o+1) ^ ℵ₀ ≤ ℵ_(o+1) * ℵ_o ^ ℵ₀`. Every `ℕ`-sequence in `ω_(o+1)` is bounded, since
`ℵ_(o+1)` is regular and uncountable. -/
theorem aleph_add_one_power_aleph0_le (o : Ordinal.{u}) :
    ℵ_ (o + 1) ^ ℵ₀ ≤ ℵ_ (o + 1) * ℵ_ o ^ ℵ₀ := by
  set κ : Cardinal.{u} := ℵ_ (o + 1)
  have hX : #κ.ord.ToType = κ := mk_ord_toType κ
  have hreg : κ.IsRegular := isRegular_aleph_add_one o
  -- every sequence is bounded
  have hbdd : ∀ g : ℕ → κ.ord.ToType, ∃ x : κ.ord.ToType, ∀ i, g i < x := by
    intro g
    by_contra hng
    push Not at hng
    have hcof : IsCofinal (range g) := by
      intro x
      obtain ⟨i, hi⟩ := hng x
      exact ⟨g i, mem_range_self i, hi⟩
    have h1 : Order.cof κ.ord.ToType ≤ #(range g) := Order.cof_le hcof
    have h2 : #(range g) ≤ ℵ₀ := by
      have : Countable (range g) := (countable_range g).to_subtype
      exact mk_le_aleph0
    have h3 : Order.cof κ.ord.ToType = κ := by
      simp only [cof_toType, hreg.cof_ord]
    have h4 : ℵ₀ < κ := (aleph0_lt_aleph_one).trans_le
      (aleph_le_aleph.mpr (by simp))
    exact absurd (h3 ▸ h1.trans h2) (not_le.mpr h4)
  let T : κ.ord.ToType → Set (ℕ → κ.ord.ToType) := fun x => {g | ∀ i, g i < x}
  have hcover : (univ : Set (ℕ → κ.ord.ToType)) = ⋃ x, T x := by
    ext g
    simp only [mem_univ, mem_iUnion, true_iff]
    exact hbdd g
  have hT : ∀ x, #(T x) ≤ ℵ_ o ^ ℵ₀ := by
    intro x
    have hinj : Function.Injective (fun g : T x => fun i => (⟨g.1 i, g.2 i⟩ : Iio x)) := by
      intro g g' h
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun h i)
    have hIio : #(Iio x) ≤ ℵ_ o := by
      have h := mk_Iio_lt x (by rw [mk_ord_toType, type_toType])
      rw [mk_ord_toType] at h
      have h' : #(Iio x) < Order.succ (ℵ_ o) := by rw [succ_aleph]; exact h
      exact Order.lt_succ_iff.mp h'
    calc #(T x) ≤ #(ℕ → Iio x) := mk_le_of_injective hinj
      _ = #(Iio x) ^ ℵ₀ := by simp
      _ ≤ ℵ_ o ^ ℵ₀ := power_le_power_right hIio
  calc κ ^ ℵ₀ = #(ℕ → κ.ord.ToType) := by simp [hX]
    _ = #(univ : Set (ℕ → κ.ord.ToType)) := mk_univ.symm
    _ = #(⋃ x, T x) := by rw [hcover]
    _ ≤ #κ.ord.ToType * ⨆ x, #(T x) := mk_iUnion_le T
    _ ≤ κ * ℵ_ o ^ ℵ₀ := by
      rw [hX]
      exact mul_le_mul' le_rfl (ciSup_le' hT)

/-- If `2 ^ ℵ₀ < ℵ_ω`, then `ℵ_n ^ ℵ₀ < ℵ_ω` for every finite `n`. -/
theorem aleph_nat_power_aleph0_lt (hcont : (2 : Cardinal.{u}) ^ ℵ₀ < ℵ_ ω) (n : ℕ) :
    ℵ_ (n : Ordinal.{u}) ^ ℵ₀ < ℵ_ ω := by
  induction n with
  | zero =>
    simpa [aleph_zero, power_self_eq le_rfl] using hcont
  | succ n ih =>
    have hlt : ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) < ℵ_ ω :=
      aleph_lt_aleph.mpr (natCast_lt_omega0 _)
    calc ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) ^ ℵ₀
        ≤ ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) * ℵ_ (n : Ordinal.{u}) ^ ℵ₀ := by
          rw [Nat.cast_succ]; exact aleph_add_one_power_aleph0_le _
      _ < ℵ_ ω := mul_lt_of_lt (aleph0_le_aleph _) hlt ih

/-- König: if `k < n k` for all `k`, then `ℵ_{ω+1} ≤ ∏ₖ ℵ_(n k)`. -/
theorem aleph_omega_add_one_le_prod (n : ℕ → ℕ) (hn : ∀ k, k < n k) :
    ℵ_ (ω + 1) ≤ prod fun k => (ℵ_ (n k : Ordinal.{u}) : Cardinal.{u}) := by
  have hsum : ℵ_ ω ≤ sum fun k : ℕ => (ℵ_ (k : Ordinal.{u}) : Cardinal.{u}) := by
    rw [aleph_limit isSuccLimit_omega0]
    refine ciSup_le' fun a => ?_
    obtain ⟨k, hk⟩ := lt_omega0.mp a.2
    rw [hk]
    exact le_sum (fun k : ℕ => (ℵ_ (k : Ordinal.{u}) : Cardinal.{u})) k
  have hlt := sum_lt_prod (fun k : ℕ => (ℵ_ (k : Ordinal.{u}) : Cardinal.{u}))
    (fun k => ℵ_ (n k : Ordinal.{u})) fun k => aleph_lt_aleph.mpr (by exact_mod_cast hn k)
  rw [← succ_aleph]
  exact Order.succ_le_of_lt (hsum.trans_lt hlt)

/-- **Claim R.** Suppose `2 ^ ℵ₀ < ℵ_ω`, `1 ≤ m`, and `ℵ_n ↛ (ℵ_m, (3)_ω)²` for infinitely many
`n`. Then `ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_ω)²`, i.e. `CardinalCountableColorRamsey ℵ_(ω+1)` fails.
A conditional sufficient condition only; not a solution of Erdős 1168. -/
theorem claimR (hcont : (2 : Cardinal.{u}) ^ ℵ₀ < ℵ_ ω) (m : ℕ) (hm : 1 ≤ m) (N : Set ℕ)
    (hN : N.Infinite) (hloc : ∀ n ∈ N, LocalWitness (ℵ_ (n : Ordinal.{u})) (ℵ_ (m : Ordinal.{u}))) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{u}) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- levels `n k > k` taken from `N`
  choose n hnN hn using fun k : ℕ => Set.Infinite.exists_gt hN k
  let X : ℕ → Type u := fun k => (ℵ_ (n k : Ordinal.{u}) : Cardinal.{u}).ord.ToType
  choose c hc0 hctri using fun k => hloc (n k) (hnN k)
  -- `ℵ_{ω+1}` distinct branches
  have hbr : #(ℵ_ (ω + 1) : Cardinal.{u}).ord.ToType ≤ #(∀ k, X k) := by
    rw [mk_ord_toType, mk_pi]
    simpa [X, mk_ord_toType] using aleph_omega_add_one_le_prod n hn
  obtain ⟨F⟩ := hbr
  rw [← localWitness_self_iff]
  refine ⟨treeColoring c F, fun A hA => ?_, treeColoring_noPosTriangle c hctri F F.injective⟩
  have hloc' : ∀ k (S : Set (X k)), IsZeroHom (c k) S → #S ≤ ℵ_ (m : Ordinal.{u}) := by
    intro k S hS
    have h := hc0 k S hS
    rw [Nat.cast_add, Nat.cast_one, ← succ_aleph] at h
    exact Order.lt_succ_iff.mp h
  have hA' := mk_le_of_isZeroHom c F F.injective _ hloc' hA
  rw [add_one_eq (aleph0_le_aleph _)] at hA'
  refine hA'.trans_lt ((aleph_nat_power_aleph0_lt hcont m).trans ?_)
  exact aleph_lt_aleph.mpr (Order.lt_add_one_iff.mpr le_rfl)

end Erdos1168.ClaimR

#print axioms Erdos1168.ClaimR.localWitness_self_iff
#print axioms Erdos1168.ClaimR.aleph_add_one_power_aleph0_le
#print axioms Erdos1168.ClaimR.aleph_nat_power_aleph0_lt
#print axioms Erdos1168.ClaimR.aleph_omega_add_one_le_prod
#print axioms Erdos1168.ClaimR.claimR
