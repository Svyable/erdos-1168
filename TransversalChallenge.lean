module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Sym.Sym2

/-!
# Directional thresholds for infinite independent transversals

Let μ be an infinite cardinal, κ a common lower bound on block sizes, and
consider pairwise disjoint blocks with forbidden pairs (color zero). A
positive transversal selects one vertex per block without a forbidden pair.

For all well-ordered families of cardinality at most μ, backward-only
bounds of μ on forbidden neighbors into an earlier block guarantee a
transversal exactly when κ > μ⁺. With bounds in both directions the sharp
criterion becomes κ > μ. Countable families already witness the backward
lower bound: an ordinal-height coloring forces a descending sequence.

For exactly θ infinite blocks indexed by the initial ordinal of θ, bounds
of μ in the forward direction (from earlier vertices into later blocks)
give the exact criterion μ < κ and θ ≤ κ, whether or not reverse bounds
are imposed. Greedy choice works because each earlier index segment has
cardinality less than θ. The two lower obstructions are constant-zero
coloring and equal-label collisions. Binary compression preserves exactly
the forbidden neighborhoods and the positive-transversal predicate.

The quantifiers are universal over the prescribed graph/block data;
these are not individual instance thresholds. No GCH or regularity
assumptions are used. The general backward-only threshold for θ > μ
is deliberately outside this profile. Binary compression need not
preserve triangle-free positive colors, so no resolution of Erdős 1168
or 1218 follows. Mathematical priority and independent editorial review
remain open. See research/ordered-transversal-dichotomy.md and
research/FORWARD-TRANSVERSAL-REDUCTION.md for source arguments and credits.
-/

@[expose] public section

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

/-- For an initial-ordinal family of exactly `θ` disjoint blocks, each
of size at least `κ`, require zero-neighborhoods into later blocks
to have size at most `μ`. If `twoSided` is true also require the
backward bounds. -/
def ForwardTransversalProperty (μ θ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, (if twoSided then i ≠ j else j < i) → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- The binary restriction of the forward transversal property, with
the same forbidden color zero. -/
def BinaryForwardTransversalProperty (μ θ κ : Cardinal.{0}) (twoSided : Bool) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ p, c p ≤ 1) →
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, (if twoSided then i ≠ j else j < i) → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- The exact threshold with forward bounds, with or without additional
backward bounds, is `max μ⁺ θ` for infinite `μ, θ`. -/
theorem forward_transversal_iff (μ θ κ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hθ : ℵ₀ ≤ θ) (twoSided : Bool) :
    ForwardTransversalProperty μ θ κ twoSided ↔ μ < κ ∧ θ ≤ κ := by
  sorry

/-- Every local positive-transversal question reduces to two colors
without changing the zero-neighborhoods. -/
theorem forward_binary_iff (μ θ κ : Cardinal.{0}) (twoSided : Bool) :
    ForwardTransversalProperty μ θ κ twoSided ↔
      BinaryForwardTransversalProperty μ θ κ twoSided := by
  sorry

end Erdos1168.TransversalSharpness
