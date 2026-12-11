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

/-- The classical large-continuum case: if `ℵ_(ω+1) ≤ 2 ^ ℵ₀` the negative relation
holds in ZFC (Garti–Hayut–Shelah, arXiv:2502.16625v2, introduction). -/
theorem under_large_continuum (hc : ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{v}) := by
  sorry

/-- The negative relation under stick at `ℵ_ω` or a large continuum. -/
theorem under_stick_or_large_continuum
    (h : StickAtAlephOmega ∨ ℵ_ (ω + 1) ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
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

/-! An independent statement of the finite-successor localization criterion.
No proof modules are imported. The predicates express existence of a family
of size at most κ, not a selected family or an assumption of PCF. -/

namespace Erdos1168.FiniteLocalization

open Cardinal Ordinal Set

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

noncomputable def up (c : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => c
  | d + 1 => Order.succ (up c d)


abbrev Alph (μ : ℕ → Cardinal.{u}) (d : ℕ) (n : ℕ) : Type u :=
  (up (μ n) d).ord.ToType


/-- Exact finite-successor localization criterion, expressed at every
infinite cardinal bound κ rather than introducing a minimum-cardinal
operator. The d=0 case is the unrestricted full-width slalom. -/
theorem finite_successor_iff (μ : ℕ → Cardinal.{u}) (κ : Cardinal.{u})
    (hμ : ∀ n, ℵ₀ ≤ μ n) (hκ : ℵ₀ ≤ κ) (d : ℕ) :
    HasLoc (Alph μ d) μ κ ↔ ∀ j : ℕ, j < d → HasDom (Alph μ (j+1)) κ := by
  sorry

end Erdos1168.FiniteLocalization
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

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- Parallel partial transversals: a strict bound on each predecessor
cardinality suffices, even when the total number of blocks is `ρ`. -/
theorem backward_transversal_parallel
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (μ ρ : Cardinal.{0}) (hρ : ℵ₀ ≤ ρ) (hμρ : μ < ρ)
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

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- Universal backward-bounded positive-transversal property for exactly
`θ` blocks indexed by the initial ordinal of `θ`. -/
def BackwardTransversalProperty (μ θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- Exact backward threshold for positive degree bound and infinite block count.
No GCH or regularity assumption is needed. -/
theorem backward_transversal_iff (μ θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hθ : ℵ₀ ≤ θ) :
    BackwardTransversalProperty μ θ κ ↔ Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ := by
  sorry

end Erdos1168.TransversalSharpness

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- Forward threshold for any positive degree bound. -/
theorem forward_transversal_positive_iff (μ θ κ : Cardinal.{0}) (hμ : 1 ≤ μ)
    (hθ : ℵ₀ ≤ θ) (twoSided : Bool) :
    ForwardTransversalProperty μ θ κ twoSided ↔ μ < κ ∧ θ ≤ κ := by
  sorry

/-- A uniform backward bound `μ` and forward bound `ν` for a family
of exactly `θ` blocks, each with cardinality at least `κ`. -/
def AsymmetricTransversalProperty (μ ν θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) →
    (∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ ν) →
    ∃ f : θ.ord.ToType → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0

/-- Exact asymmetric directional threshold: either the backward guarantee
or the forward guarantee suffices, and their minimum is optimal. -/
theorem asymmetric_transversal_iff (μ ν θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hθ : ℵ₀ ≤ θ) :
    AsymmetricTransversalProperty μ ν θ κ ↔
      (Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ) ∨
      (ν < κ ∧ θ ≤ κ) := by
  sorry

end Erdos1168.TransversalSharpness

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- A family of at most κ sets of size at least κ has pairwise disjoint
subsets of size exactly κ, for every infinite cardinal κ (including singular
ones). This is a pure cardinal refinement lemma. -/
theorem exists_disjoint_cardinal_refinement {I V : Type}
    (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (W : I → Set V) (hW : ∀ i, κ ≤ #(W i)) :
    ∃ U : I → Set V, (∀ i, U i ⊆ W i) ∧
      (∀ i, #(U i) = κ) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) := by
  sorry

/-- Strong version: blocks may overlap, and one asks for κ pairwise
vertex-disjoint transversals, encoded by one jointly injective map. -/
def PackedTransversalProperty (μ ν θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ) →
    (∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν) →
    ∃ f : κ.ord.ToType × θ.ord.ToType → V,
      Function.Injective f ∧ (∀ t i, f (t,i) ∈ W i) ∧
      ∀ t i j, i < j → c s(f (t,i), f (t,j)) ≠ 0

/-- Removing disjointness and requiring a full packing of κ transversals
does not increase the exact threshold, for infinite κ. -/
theorem packed_transversal_iff (μ ν θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hθ : ℵ₀ ≤ θ) (hκ : ℵ₀ ≤ κ) :
    PackedTransversalProperty μ ν θ κ ↔
      (Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ) ∨
      (ν < κ ∧ θ ≤ κ) := by
  sorry

end Erdos1168.TransversalSharpness

namespace Erdos1168.TransversalSharpness

open Cardinal Ordinal Set

/-- A compatible partial transversal on fewer than κ indices extends
to a full positive transversal when both directional bounds are <κ. -/
theorem positive_transversal_extend
    {I V : Type} [LinearOrder I] [WellFoundedLT I]
    (κ μ ν : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (hμ : μ < κ) (hν : ν < κ)
    (hpred : ∀ i : I, #(Set.Iio i) < κ)
    (W : I → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, κ ≤ #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hback : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ)
    (hfor : ∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν)
    (S : Set I) (hS : #S < κ) (p : ∀ i : S, W i.1)
    (hp : ∀ i j : S, i.1 < j.1 → c s((p i).1,(p j).1) ≠ 0) :
    ∃ f : ∀ i : I, W i,
      (∀ i : S, f i.1 = p i) ∧
      ∀ i j, i < j → c s((f i).1,(f j).1) ≠ 0 := by
  sorry

/-- Strong coloring (a partition into independent transversals) for
equal-sized disjoint blocks. Every vertex occurs at exactly one label
within its block. The proof works for singular κ. -/
theorem positive_transversal_factorization
    (κ μ ν θ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (hμ : μ < κ) (hν : ν < κ) (hθ : θ ≤ κ)
    (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ)
    (hW : ∀ i, #(W i) = κ)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hback : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ)
    (hfor : ∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν) :
    ∃ f : κ.ord.ToType → ∀ i : θ.ord.ToType, W i,
      (∀ i, Function.Bijective (fun t => f t i)) ∧
      ∀ t i j, i < j → c s((f t i).1,(f t j).1) ≠ 0 := by
  sorry

end Erdos1168.TransversalSharpness
