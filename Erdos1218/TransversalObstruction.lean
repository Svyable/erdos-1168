module

public import Erdos1218.EHR1168

/-!
# Cross-block obstruction to a bounded zero-neighborhood coloring

This is the finite-cardinal-bound/free-transversal component of the proposed
obstruction to the height-coloring route for corrected Erdős 1218. It is not
a proof of 1218. It deliberately assumes the large disjoint blocks and the
cross-block zero-neighborhood bound, isolating the step that uses 1168's
free-transversal theorem. The remaining cofinality recursion and Erdős–Rado
applications are separate obligations.

See https://github.com/Svyable/erdos-1218-palomar/pull/8.
-/

@[expose] public section

open Cardinal Set
open Erdos1218.EHR

universe u

namespace Erdos1168.Obstruction

variable {V I : Type u} [LinearOrder I]

/-- A family of disjoint blocks with uniformly small backward zero-neighborhoods
admits a transversal all of whose cross-block edges have positive color. -/
theorem positive_transversal
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (W : I → Set V) (hW : ∀ i, Order.succ μ < #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (c : Sym2 V → ℕ)
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ W i) ∧
      ∀ i j, i < j → c s(f i, f j) ≠ 0 := by
  classical
  let B (x : V) (i : I) : Set V :=
    {y | y ∈ W i ∧ c s(y, x) = 0 ∧ ∃ j, i < j ∧ x ∈ W j}
  let back (x : V) : Set V := ⋃ i, B x i
  have hB (x : V) (i : I) : #(B x i) ≤ μ := by
    by_cases h : ∃ j, i < j ∧ x ∈ W j
    · obtain ⟨j, hij, hx⟩ := h
      exact (mk_le_mk_of_subset (show B x i ⊆ {y : V | y ∈ W i ∧ c s(y, x) = 0}
        from fun _ hy => ⟨hy.1, hy.2.1⟩)).trans (hsmall i j hij x hx)
    · have he : B x i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h hy.2.2
      rw [he, mk_empty]
      exact zero_le _
  have hback (x : V) : #(back x) ≤ μ :=
    (mk_iUnion_le_mul (B x) (hB x)).trans
      ((mul_le_mul' hI le_rfl).trans (mul_eq_self hμ).le)
  obtain ⟨T, -, hmeet, hfree⟩ :=
    exists_free_transversal hμ back hback hI W hW
  let f (i : I) := (hmeet i).choose
  have hfT (i : I) : f i ∈ T := (hmeet i).choose_spec.1
  have hfW (i : I) : f i ∈ W i := (hmeet i).choose_spec.2
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact (Set.disjoint_left.mp (hdis i j hn)) (hfW i) (he ▸ hfW j)
  refine ⟨f, hinj, hfW, ?_⟩
  intro i j hij hz
  have hmem : f i ∈ back (f j) :=
    mem_iUnion.2 ⟨i, hfW i, hz, j, hij, hfW j⟩
  exact hfree (f j) (hfT j) (f i) (hfT i)
    (fun he => hij.ne (hinj he.symm)) hmem

/-- Abstract contradiction when the index size already forces a zero edge in
every injective sequence. For a countable coloring with triangle-free positive
colors, pair Erdős–Rado supplies this last hypothesis at the appropriate size. -/
theorem no_bounded_zero_blocks
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) (hI : #I ≤ μ)
    (W : I → Set V) (hW : ∀ i, Order.succ μ < #(W i))
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (c : Sym2 V → ℕ)
    (hsmall : ∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y, x) = 0} : Set V) ≤ μ)
    (hzero : ∀ f : I → V, Function.Injective f → ∃ i j, i < j ∧ c s(f i, f j) = 0) :
    False := by
  obtain ⟨f, hf, -, hpos⟩ := positive_transversal μ hμ hI W hW hdis c hsmall
  obtain ⟨i, j, hij, hz⟩ := hzero f hf
  exact hpos i j hij hz

end Erdos1168.Obstruction

#print axioms Erdos1168.Obstruction.positive_transversal
#print axioms Erdos1168.Obstruction.no_bounded_zero_blocks
