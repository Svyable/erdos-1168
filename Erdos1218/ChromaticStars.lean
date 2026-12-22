module

public import Erdos1218.RainbowClique
public import Erdos1218.FirstDifferenceWiring

/-!
# Nested stars whose colours exceed prescribed chromatic bounds

At each stage remove every colour admitting a proper labelling by its
assigned palette, simultaneously, by taking one large signature fibre.
The large-star theorem then supplies a surviving colour. The next stage
may use an entirely different family of palettes.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique

variable {V : Type} (c : Sym2 V → ℕ) {μ : Cardinal.{0}}

/-- The graph of colour n+1 on A admits vertex labels in X. -/
def LabelsOn (A : Set V) (n : ℕ) (X : Type) : Prop :=
  ∃ l : V → X, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c s(a,b) = n+1 → l a ≠ l b

theorem chromatic_star (hμ : ℵ₀ ≤ μ)
    (hit : ∀ B : Set V, μ < #B → ¬ ZeroOn c B)
    (A : Set V) (hA : μ < #A) (X : ℕ → Type) [∀ n, Nonempty (X n)]
    (small : #(∀ n, X n) ≤ μ) :
    ∃ x ∈ A, ∃ n, μ < #(star c A x n) ∧ ¬ LabelsOn c A n (X n) := by
  classical
  have label (n : ℕ) : ∃ l : V → X n, LabelsOn c A n (X n) →
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c s(a,b) = n+1 → l a ≠ l b := by
    by_cases h : LabelsOn c A n (X n)
    · obtain ⟨l, hl⟩ := h
      exact ⟨l, fun _ => hl⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun he => (h he).elim⟩
  choose l hl using label
  let f (a : A) (n : ℕ) := l n a.val
  have hr := isRegular_succ hμ
  obtain ⟨p, hp⟩ := infinite_pigeonhole_card f (Order.succ μ)
    (Order.succ_le_iff.mpr hA) hr.aleph0_le (by
      rw [hr.cof_ord]
      exact small.trans_lt (Order.lt_succ μ))
  let B : Set V := Subtype.val '' (f ⁻¹' {p})
  have hb : μ < #B := by
    unfold B
    rw [mk_image_eq Subtype.val_injective]
    exact Order.succ_le_iff.mp hp
  have sub : B ⊆ A := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have same (a : V) (ha : a ∈ B) (n : ℕ) : l n a = p n := by
    obtain ⟨b, h, rfl⟩ := ha
    exact congrFun (show f b = p from h) n
  rcases large_star_or_zero c hμ B hb with ⟨x,hx,n,hn⟩ | ⟨D,_,hd,hz⟩
  · have inc : star c B x n ⊆ star c A x n := fun _ h => ⟨sub h.1, h.2⟩
    refine ⟨x, sub hx, n, hn.trans_le (mk_le_mk_of_subset inc), fun he => ?_⟩
    have hne : (star c B x n).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Cardinal.mk_eq_zero _] at hn
      exact hn.not_ge zero_le
    obtain ⟨y, hy, hxy, hc⟩ := hne
    exact hl n he x (sub hx) y (sub hy) hxy hc ((same x hx n).trans (same y hy n).symm)
  · exact (hit D hd hz).elim

/-- The chromatic lower bound holds on the current set, before taking
the next neighbourhood. No nonempty intersection at infinity is assumed. -/
theorem nested_chromatic_stars (hμ : ℵ₀ ≤ μ)
    (hit : ∀ B : Set V, μ < #B → ¬ ZeroOn c B)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False)
    (A : Set V) (hA : μ < #A) (X : ℕ → ℕ → Type) [∀ i n, Nonempty (X i n)]
    (small : ∀ i, #(∀ n, X i n) ≤ μ) :
    ∃ (R : ℕ → Set V) (x : ℕ → V) (n : ℕ ↪ ℕ),
      R 0 = A ∧ (∀ i, μ < #(R i)) ∧ (∀ i, x i ∈ R i) ∧
      (∀ i, R (i+1) = star c (R i) (x i) (n i)) ∧
      ∀ i, ¬ LabelsOn c (R i) (n i) (X i (n i)) := by
  classical
  let Q := {S : Set V // μ < #S}
  choose a ha b hb using fun (i : ℕ) (S : Q) =>
    chromatic_star c hμ hit S.val S.property (X i) (small i)
  let R : ℕ → Q := Nat.rec ⟨A, hA⟩ (fun i S =>
    ⟨star c S.val (a i S) (b i S), (hb i S).1⟩)
  let x i := a i (R i)
  let n i := b i (R i)
  have hm : Antitone (fun i => (R i).val) :=
    antitone_nat_of_succ_le fun _ _ h => h.1
  have pair {i j : ℕ} (h : i < j) : x i ≠ x j ∧ c s(x i,x j) = n i + 1 := by
    have hj : x j ∈ star c (R i).val (x i) (n i) :=
      hm (show i+1 ≤ j from h) (ha j (R j))
    exact hj.2
  have diff {i j : ℕ} (h : i < j) : n i ≠ n j := by
    intro he
    have p := pair h
    have q := pair (h.trans (Nat.lt_succ_self j))
    have r := pair (Nat.lt_succ_self j)
    exact htri (n i) _ _ _ p.1 q.1 r.1 p.2 q.2 (he ▸ r.2)
  have inj : Function.Injective n := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => diff h he.symm)
      (le_of_not_gt fun h => diff h he)
  exact ⟨fun i => (R i).val, x, ⟨n, inj⟩, rfl, fun i => (R i).property,
    fun i => ha i (R i), fun _ => rfl, fun i => (hb i (R i)).2⟩

open Ordinal Erdos1218.EHR Erdos1168.FirstDifference

/-- At the Erdős 1168 cardinal, every witness in the small-continuum
case has infinitely many distinct colours beating continuum labels,
even inside the successive common neighbourhoods. -/
theorem chromatic_stars_1168 (d : Sym2 Vtx → ℕ) (hw : ¬ RamseyAlternative d)
    (hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω) (A : Set Vtx) (ha : #A = ℵ_ (ω+1)) :
    ∃ (R : ℕ → Set Vtx) (x : ℕ → Vtx) (n : ℕ ↪ ℕ),
      R 0 = A ∧ (∀ i, ℵ_ ω < #(R i)) ∧ (∀ i, x i ∈ R i) ∧
      (∀ i, R (i+1) = star d (R i) (x i) (n i)) ∧
      ∀ i, ¬ LabelsOn d (R i) (n i) (Set ℕ) := by
  have hit (B : Set Vtx) (hb : ℵ_ ω < #B) (hz : ZeroOn d B) : False := by
    apply hw
    refine Or.inl ⟨B, hz, le_antisymm ((mk_set_le B).trans mk_Vtx.le) ?_⟩
    exact succ_aleph_omega.ge.trans (Order.succ_le_iff.mpr hb)
  refine nested_chromatic_stars d (aleph0_le_aleph ω) hit
    (fun n x y z p q r e f g => hw (Or.inr ⟨n,x,y,z,p,q,r,e,f,g⟩)) A ?_
    (fun _ _ => Set ℕ) ?_
  · rw [ha, ← succ_aleph_omega]
    exact Order.lt_succ _
  · intro i
    change #(ℕ → Set ℕ) ≤ ℵ_ ω
    simp only [mk_arrow, mk_set, mk_nat, Cardinal.lift_id, ← power_mul, mul_eq_self le_rfl]
    exact hc

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.chromatic_star
#print axioms Erdos1168.RainbowClique.nested_chromatic_stars
#print axioms Erdos1168.RainbowClique.chromatic_stars_1168
