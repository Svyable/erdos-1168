module

public import Erdos1218.EHR1168
public import Mathlib.Order.Zorn

/-! # Hereditary infinite cliques in successor-cardinal colorings

The positive edges of a coloring meet every large set exactly when every
large set contains an infinite clique of positive edges. If the positive
colors are triangle-free, the clique can be chosen with distinct row colors.
Here large means cardinality strictly greater than an infinite cardinal μ.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique

variable {V : Type} (c : Sym2 V → ℕ)

def ZeroOn (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = 0

def star (A : Set V) (x : V) (n : ℕ) : Set V :=
  {y | y ∈ A ∧ x ≠ y ∧ c s(x,y) = n + 1}

/-- Maximal zero sets dominate their complement by positive edges. -/
theorem exists_zero_cover (A : Set V) :
    ∃ M ⊆ A, ZeroOn c M ∧
      ∀ y ∈ A, y ∉ M → ∃ x ∈ M, ∃ n, y ∈ star c A x n := by
  classical
  let P : Set (Set V) := {S | S ⊆ A ∧ ZeroOn c S}
  obtain ⟨M, hM⟩ := zorn_subset P (by
    intro C hC chain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS => subset_sUnion_of_mem hS⟩
    · rintro x ⟨S, hs, hx⟩
      exact (hC hs).1 hx
    · rintro x ⟨S, hs, hx⟩ y ⟨T, ht, hy⟩ hxy
      rcases eq_or_ne S T with rfl | hne
      · exact (hC hs).2 x hx y hy hxy
      rcases chain hs ht hne with h | h
      · exact (hC ht).2 x (h hx) y hy hxy
      · exact (hC hs).2 x hx y (h hy) hxy)
  have hm : M ⊆ A ∧ ZeroOn c M := hM.prop
  let U (x : M) := ⋃ n, star c A x.1 n
  have hcover : A ⊆ M ∪ ⋃ x, U x := by
    intro y hy
    by_contra hbad
    have hym : y ∉ M := fun hyM => hbad (Or.inl hyM)
    have hz (x : V) (hx : x ∈ M) : c s(x,y) = 0 := by
      cases he : c s(x,y) with
      | zero => rfl
      | succ n =>
        exact False.elim (hbad (Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,
          mem_iUnion.mpr ⟨n, hy, fun h => hym (h ▸ hx), he⟩⟩)))
    have hi : insert y M ∈ P := by
      refine ⟨insert_subset hy hm.1, ?_⟩
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact False.elim (hab rfl)
      · rw [Sym2.eq_swap]
        exact hz b hb
      · exact hz a ha
      · exact hm.2 a ha b hb hab
    have he := hM.eq_of_subset hi (subset_insert y M)
    exact hym (by rw [he]; exact mem_insert y M)
  refine ⟨M, hm.1, hm.2, ?_⟩
  intro y hy hnot
  obtain ⟨x, hx⟩ := mem_iUnion.mp ((hcover hy).resolve_left hnot)
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact ⟨x, x.2, n, hn⟩

/-- Every large set has a large monochromatic positive star, or a large
zero-homogeneous subset. -/
theorem large_star_or_zero {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (A : Set V) (hA : μ < #A) :
    (∃ x ∈ A, ∃ n, μ < #(star c A x n)) ∨
      ∃ B ⊆ A, μ < #B ∧ ZeroOn c B := by
  classical
  obtain ⟨M, hsub, hz, hdom⟩ := exists_zero_cover c A
  by_cases hbig : μ < #M
  · exact Or.inr ⟨M, hsub, hbig, hz⟩
  left
  by_contra! hn
  let U (x : M) := ⋃ n, star c A x.1 n
  have small (x : M) : #(U x) ≤ μ := by
    have h := Erdos1218.EHR.mk_iUnion_le_mul _ (hn x.1 (hsub x.2))
    rw [mk_nat] at h
    exact h.trans ((mul_le_mul' hμ le_rfl).trans (mul_eq_self hμ).le)
  have hcover : A ⊆ M ∪ ⋃ x, U x := by
    intro y hy
    by_cases h : y ∈ M
    · exact Or.inl h
    obtain ⟨x, hx, n, hn'⟩ := hdom y hy h
    exact Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩, mem_iUnion.mpr ⟨n,hn'⟩⟩)
  have hu := Erdos1218.EHR.mk_iUnion_le_mul U small
  have hm' : #M ≤ μ := le_of_not_gt hbig
  have hu' := hu.trans ((mul_le_mul' hm' le_rfl).trans (mul_eq_self hμ).le)
  exact hA.not_ge ((mk_le_mk_of_subset hcover).trans ((mk_union_le _ _).trans
    ((add_le_add hm' hu').trans (add_eq_self hμ).le)))

/-- At each finite stage, the next choices still form a large set. -/
theorem nested_positive_stars {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (hit : ∀ B : Set V, μ < #B → ¬ ZeroOn c B) (A : Set V) (hA : μ < #A) :
    ∃ (R : ℕ → Set V) (x : ℕ → V) (n : ℕ → ℕ),
      R 0 = A ∧ (∀ i, μ < #(R i)) ∧ (∀ i, x i ∈ R i) ∧
      ∀ i, R (i+1) = star c (R i) (x i) (n i) := by
  classical
  let Q := {S : Set V // μ < #S}
  have step (S : Q) : ∃ x ∈ S.1, ∃ n, μ < #(star c S.1 x n) := by
    rcases large_star_or_zero c hμ S.1 S.2 with h | ⟨B, _, hb, hz⟩
    · exact h
    · exact (hit B hb hz).elim
  choose x hx n hn using step
  let R : ℕ → Q := Nat.rec ⟨A, hA⟩ (fun _ S => ⟨star c S.1 (x S) (n S), hn S⟩)
  exact ⟨fun i => (R i).1, fun i => x (R i), fun i => n (R i),
    rfl, fun i => (R i).2, fun i => hx (R i), fun _ => rfl⟩

/-- Under triangle-freeness, every large set contains a clique on which
the earlier vertex determines the edge color injectively. -/
theorem hereditary_rainbow_iff {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False) :
    (∀ B : Set V, μ < #B → ¬ ZeroOn c B) ↔
    ∀ A : Set V, μ < #A → ∃ (x : ℕ ↪ V) (n : ℕ ↪ ℕ),
      (∀ i, x i ∈ A) ∧ ∀ i j, i < j → c s(x i,x j) = n i + 1 := by
  constructor
  · intro hit A hA
    obtain ⟨R, x, n, h0, _, hx, hs⟩ := nested_positive_stars c hμ hit A hA
    have hm : Antitone R := antitone_nat_of_succ_le fun i => by
      rw [hs i]
      exact fun _ h => h.1
    have pair {i j : ℕ} (h : i < j) :
        x i ≠ x j ∧ c s(x i,x j) = n i + 1 := by
      have hj := hm (show i+1 ≤ j from h) (hx j)
      rw [hs i] at hj
      exact hj.2
    have xi : Function.Injective x := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact ((pair h).1 he).elim
      · exact h
      · exact ((pair h).1 he.symm).elim
    have diff {i j : ℕ} (h : i < j) : n i ≠ n j := by
      intro he
      have h₁ := pair h
      have h₂ := pair (h.trans (Nat.lt_succ_self j))
      have h₃ := pair (Nat.lt_succ_self j)
      exact htri (n i) _ _ _ h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 (he ▸ h₃.2)
    have ni : Function.Injective n := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact (diff h he).elim
      · exact h
      · exact (diff h he.symm).elim
    exact ⟨⟨x, xi⟩, ⟨n, ni⟩, fun i => h0 ▸ hm (Nat.zero_le i) (hx i),
      fun _ _ h => (pair h).2⟩
  · intro hall A hA hz
    obtain ⟨x, n, hx, he⟩ := hall A hA
    exact Nat.succ_ne_zero (n 0) ((he 0 1 (by decide)).symm.trans
      (hz _ (hx 0) _ (hx 1) (fun h => Nat.zero_ne_one (x.injective h))))

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.large_star_or_zero
#print axioms Erdos1168.RainbowClique.nested_positive_stars
#print axioms Erdos1168.RainbowClique.hereditary_rainbow_iff
