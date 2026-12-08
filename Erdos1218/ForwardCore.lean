module

public import Erdos1218.RainbowClique

/-! # Hereditary forward-fiber core of a partition witness

No cardinal arithmetic beyond infinite cardinal addition and multiplication.
Every large set has only a small exceptional set of vertices without
arbitrarily high large forward color fibers. Removing those exceptions
preserves all large fibers, so the core is idempotent. -/

@[expose] public section

open Cardinal Set
open Erdos1168.RainbowClique

namespace Erdos1168.ForwardCore

variable {V : Type} [LinearOrder V]

/-- Forward neighbors of a center in one positive color, inside A. -/
def ForwardFiber (c : Sym2 V → ℕ) (A : Set V) (x : V) (n : ℕ) : Set V :=
  {y | y ∈ A ∧ x < y ∧ c s(x,y) = n+1}

/-- All positive colors indexed below m are absent between distinct vertices. -/
def AvoidsPrefix (c : Sym2 V → ℕ) (A : Set V) (m : ℕ) : Prop :=
  ∀ n < m, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ n+1

/-- The vertices with arbitrarily late large forward color fibers in A. -/
def ForwardCore (μ : Cardinal.{0}) (c : Sym2 V → ℕ) (A : Set V) : Set V :=
  {x | x ∈ A ∧ ∀ m : ℕ, ∃ n ≥ m, μ < #(ForwardFiber c A x n)}


private theorem large_subset_avoids_one (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (A : Set V) (hA : μ < #A) (n : ℕ) :
    ∃ B ⊆ A, μ < #B ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c s(x,y) ≠ n+1 := by
  classical
  let d (e : Sym2 V) : ℕ := if c e = n+1 then 1 else 0
  obtain ⟨x, hx, k, hstar⟩ | ⟨B, hBA, hB, hz⟩ :=
    large_star_or_zero d hμ A hA
  · let B := star d A x k
    have hcol (y : V) (hy : y ∈ B) : c s(x,y) = n+1 := by
      by_contra h
      have he : d s(x,y) = k+1 := hy.2.2
      simp only [d, if_neg h, Nat.zero_ne_add_one] at he
    refine ⟨B, fun y hy => hy.1, hstar, ?_⟩
    intro y hy z hz hne he
    exact htri n x y z hy.2.1 hz.2.1 hne (hcol y hy) (hcol z hz) he
  · refine ⟨B, hBA, hB, ?_⟩
    intro x hx y hy hne hc
    have he := hz x hx y hy hne
    simp only [d, if_pos hc, Nat.one_ne_zero] at he

theorem large_subset_avoids_prefix (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (A : Set V) (hA : μ < #A) (m : ℕ) :
    ∃ B ⊆ A, μ < #B ∧ AvoidsPrefix c B m := by
  induction m with
  | zero =>
    exact ⟨A, subset_rfl, hA, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨B, hBA, hB, havoid⟩ := ih
    obtain ⟨C, hCB, hC, hc⟩ := large_subset_avoids_one μ hμ c htri B hB m
    refine ⟨C, hCB.trans hBA, hC, ?_⟩
    intro n hn x hx y hy hne
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | he
    · exact havoid n hlt x (hCB hx) y (hCB hy) hne
    · subst n
      exact hc x hx y hy hne

theorem large_forward_fiber_after_prefix (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A)
    (A : Set V) (hA : μ < #A) (m : ℕ) :
    ∃ x ∈ A, ∃ n ≥ m, μ < #(ForwardFiber c A x n) := by
  classical
  obtain ⟨B, hBA, hB, havoid⟩ := large_subset_avoids_prefix μ hμ c htri A hA m
  obtain ⟨x, hx, n, hs⟩ | ⟨C, _, hC, hz⟩ := large_star_or_zero c hμ B hB
  · have hf : μ < #(ForwardFiber c B x n) := by
      by_contra! hsmall
      have hsub : star c B x n ⊆ Iic x ∪ ForwardFiber c B x n := by
        intro y hy
        by_cases h : x < y
        · exact Or.inr ⟨hy.1, h, hy.2.2⟩
        · exact Or.inl (le_of_not_gt h)
      exact (not_le_of_gt hs) ((mk_le_mk_of_subset hsub).trans
        ((mk_union_le _ _).trans
          ((add_le_add (hinit x) hsmall).trans (add_eq_self hμ).le)))
    have hn : m ≤ n := by
      by_contra! hlt
      have hne : (ForwardFiber c B x n).Nonempty := by
        by_contra! h
        rw [Set.not_nonempty_iff_eq_empty.mp h, mk_empty] at hf
        exact (not_lt_of_ge (zero_le μ)) hf
      obtain ⟨y, hy⟩ := hne
      exact havoid n hlt x hx y hy.1 hy.2.1.ne hy.2.2
    exact ⟨x, hBA hx, n, hn, hf.trans_le
      (mk_le_mk_of_subset (show ForwardFiber c B x n ⊆ ForwardFiber c A x n
        from fun y hy => ⟨hBA hy.1, hy.2⟩))⟩
  · exact (hhit C hC hz).elim

theorem forward_core_small_complement (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) :
    #(A \ ForwardCore μ c A) ≤ μ := by
  classical
  let E (m : ℕ) : Set V :=
    {x | x ∈ A ∧ ∀ n ≥ m, #(ForwardFiber c A x n) ≤ μ}
  have hE (m : ℕ) : #(E m) ≤ μ := by
    by_contra! hbig
    obtain ⟨x, hx, n, hn, hf⟩ :=
      large_forward_fiber_after_prefix μ hμ hinit c htri hhit (E m) hbig m
    have hsub : ForwardFiber c (E m) x n ⊆ ForwardFiber c A x n :=
      fun y hy => ⟨hy.1.1, hy.2⟩
    exact (not_le_of_gt hf) ((mk_le_mk_of_subset hsub).trans (hx.2 n hn))
  have hsub : A \ ForwardCore μ c A ⊆ ⋃ m, E m := by
    intro x hx
    have hnot : ¬ ∀ m : ℕ, ∃ n ≥ m, μ < #(ForwardFiber c A x n) :=
      fun h => hx.2 ⟨hx.1, h⟩
    push_neg at hnot
    obtain ⟨m, hm⟩ := hnot
    exact mem_iUnion.mpr ⟨m, hx.1, hm⟩
  have h := Erdos1218.EHR.mk_iUnion_le_mul E hE
  rw [mk_nat] at h
  exact (mk_le_mk_of_subset hsub).trans
    (h.trans ((mul_le_mul' hμ le_rfl).trans (mul_eq_self hμ).le))

theorem forward_core_large (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) (hA : μ < #A) :
    μ < #(ForwardCore μ c A) := by
  by_contra! hc
  have hb := forward_core_small_complement μ hμ hinit c htri hhit A
  have hs : A ⊆ ForwardCore μ c A ∪ (A \ ForwardCore μ c A) := by
    intro x hx
    by_cases h : x ∈ ForwardCore μ c A
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  exact (not_le_of_gt hA) ((mk_le_mk_of_subset hs).trans
    ((mk_union_le _ _).trans ((add_le_add hc hb).trans (add_eq_self hμ).le)))

theorem forward_core_idempotent (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    (hinit : ∀ x : V, #(Iic x) ≤ μ)
    (c : Sym2 V → ℕ) (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (hhit : ∀ A : Set V, μ < #A → ¬ ZeroOn c A) (A : Set V) :
    ForwardCore μ c (ForwardCore μ c A) = ForwardCore μ c A := by
  classical
  apply subset_antisymm
  · exact fun x hx => hx.1
  · intro x hx
    refine ⟨hx, ?_⟩
    intro m
    obtain ⟨n, hn, hf⟩ := hx.2 m
    refine ⟨n, hn, ?_⟩
    by_contra! hsmall
    have hb := forward_core_small_complement μ hμ hinit c htri hhit A
    have hs : ForwardFiber c A x n ⊆
        ForwardFiber c (ForwardCore μ c A) x n ∪ (A \ ForwardCore μ c A) := by
      intro y hy
      by_cases h : y ∈ ForwardCore μ c A
      · exact Or.inl ⟨h, hy.2⟩
      · exact Or.inr ⟨hy.1, h⟩
    exact (not_le_of_gt hf) ((mk_le_mk_of_subset hs).trans
      ((mk_union_le _ _).trans ((add_le_add hsmall hb).trans (add_eq_self hμ).le)))

end Erdos1168.ForwardCore

#print axioms Erdos1168.ForwardCore.large_subset_avoids_prefix
#print axioms Erdos1168.ForwardCore.large_forward_fiber_after_prefix
#print axioms Erdos1168.ForwardCore.forward_core_small_complement
#print axioms Erdos1168.ForwardCore.forward_core_large
#print axioms Erdos1168.ForwardCore.forward_core_idempotent
