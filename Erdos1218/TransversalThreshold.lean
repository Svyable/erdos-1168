module

public import Erdos1218.TransversalObstruction
public import Erdos1218.CardinalTransversalWitness

/-! Exact threshold obtained by combining the existing free-transversal
sufficiency theorem with the explicit well-founded ordinal obstruction. -/

@[expose] public section

open Cardinal Set

namespace Erdos1168.TransversalSharpness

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
  constructor
  · intro h
    by_contra hn
    have hκ : κ ≤ Order.succ μ := le_of_not_gt hn
    obtain ⟨W, c, hW, hdis, hsmall, hno⟩ :=
      weakened_block_bound_false μ hμ
    obtain ⟨f, _, hf, hp⟩ :=
      h _ W c (fun i => hκ.trans (hW i).ge) hdis hsmall
    exact hno ⟨f, hf, hp⟩
  · intro h V W c hW hdis hsmall
    have hI : #(ℕ) ≤ μ := by simpa only [Cardinal.mk_nat] using hμ
    exact Erdos1168.Obstruction.positive_transversal μ hμ hI W
      (fun i => h.trans_le (hW i)) hdis c hsmall

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.countable_transversal_iff
