module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Sym.Sym2

/-!
# Erdős 1168: independent statement for Comparator

Copied with their bodies unchanged from Google DeepMind's Formal Conjectures project
(Apache-2.0, The Formal Conjectures Authors), commit
2e9a436c2d4d8eda08b3ff28dfe73a61ac7549fd:

* `CardinalCountableColorRamsey` in
  `FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean`;
* `Cardinal.GCH` in `FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean`.

These definitions have the same bodies in Formal Conjectures at commit
74e67e9e4ae8a0ed75c27b24738b998387477332. This module imports only Mathlib.
The theorem below is the solved GCH variant, not the open ZFC problem.
-/

@[expose] public section

open Cardinal Ordinal

universe u

/--
`CardinalCountableColorRamsey κ` asserts the partition relation
`κ → (κ, 3, 3, …)²_{ℵ₀}` with countably many colors (indexed by `ℕ`).
-/
def CardinalCountableColorRamsey (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧
      #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)

namespace Cardinal

/-- The **Generalized Continuum Hypothesis**: for every ordinal `o`,
$2^{\aleph_o} = \aleph_{o+1}$. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

universe v

namespace Erdos1168

/-- Stick at the singular cardinal aleph omega: a small family of aleph-omega
subsets of the successor, with a member contained in every full-size subset. -/
def StickAtAlephOmega : Prop :=
  ∃ F : Set {S : Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType // #S = ℵ_ ω},
    #F ≤ #((ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType) ∧
      ∀ X : Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType,
        #X = ℵ_ (ω + 1) → ∃ S : F, S.1.1 ⊆ X

namespace erdos_1168.variants

/-- The classical negative partition relation of Erdős, Hajnal and Rado
under the generalized continuum hypothesis. The ZFC problem remains open. -/
theorem under_GCH (hGCH : GCH) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  sorry

/-- The classical negative partition relation assuming the local power equality. -/
theorem under_local_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  sorry

/-- Garti–Hayut–Shelah, Theorem 3.3, specialized to aleph omega. -/
theorem under_stick (hstick : StickAtAlephOmega) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  sorry

end erdos_1168.variants

end Erdos1168

namespace Erdos1168.TransversalSharpness

open Cardinal Set

/-- Universal countable-block positive-transversal property at lower bound `κ`.
The blocks are pairwise disjoint; zero-neighborhoods are bounded by `μ`
only in the backward direction. There is no restriction on positive colors. -/
def CountableTransversalProperty (μ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : ℕ → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- For every infinite cardinal `μ`, the universal countable-block
positive-transversal property holds exactly when the common lower bound
on block size strictly exceeds `μ⁺`. In particular the least sufficient
lower bound is `μ⁺⁺`. This is a local ZFC threshold, not a solution of
Erdős 1168 or 1218. -/
theorem countable_transversal_iff (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    CountableTransversalProperty μ κ ↔ Order.succ μ < κ := by
  sorry

end Erdos1168.TransversalSharpness

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- Universal independent transversal property for well-ordered block families
of cardinality at most `μ`. With `twoSided = false` only backward zero
neighborhoods are bounded; with `true` both directions are bounded.
Colors are arbitrary natural numbers, and zero is the forbidden color. -/
def OrderedTransversalProperty (μ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I], #I ≤ μ →
    ∀ (V : Type) (W : I → Set V) (c : Sym2 V → ℕ),
      (∀ i, κ ≤ #(W i)) →
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
      (∀ i j, (if twoSided then i ≠ j else i < j) → ∀ x ∈ W j,
        #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
      ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
        ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- The exact universal bound for one-sided neighborhoods. -/
theorem ordered_transversal_one_sided_iff (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    OrderedTransversalProperty μ κ false ↔ Order.succ μ < κ := by
  sorry

/-- With two-sided neighborhood bounds the exact threshold drops by one
successor cardinal. -/
theorem ordered_transversal_two_sided_iff (μ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) :
    OrderedTransversalProperty μ κ true ↔ μ < κ := by
  sorry

end Erdos1168.TransversalSharpness

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- Parallel partial transversals: a strict bound on each predecessor
cardinality suffices, even when the total number of blocks is `ρ`. -/
theorem backward_transversal_parallel
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (μ ρ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ) (hμρ : μ < ρ)
    (hI : #I ≤ ρ) (hpred : ∀ i : I, #(Set.Iio i) < ρ)
    (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, Order.succ ρ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  sorry

/-- For an initial-ordinal index family of size `θ`, backward-only
bounds suffice at the smaller cardinal `(max μ⁺ θ)⁺`. -/
theorem backward_transversal_sharper_upper
    (μ θ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hκ : Order.succ (max (Order.succ μ) θ) ≤ κ)
    (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, κ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  sorry

end Erdos1168.TransversalSharpness
