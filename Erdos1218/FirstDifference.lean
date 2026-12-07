module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Data.Set.Countable

/-!
# First-difference colourings with few nodes (Observation O3/O3′)

Formalizes `research/IN-EXTENSION-WITNESSES.md` §3 and `research/GENERIC-TREE-OMEGA2.md` §1
(Svyable/erdos-1168). Let `x a : ι → Bool` be distinct binary sequences along a well-order
`ι`, with `κ ≤ #A` of them. Colour a pair by `h` applied to the meet node, i.e. the level of
the first difference together with the common initial segment. Assume:

* every countable set of levels is bounded (an abstract form of `cf μ > ω`);
* the generated tree has fewer than `κ` nodes;
* `κ` is regular.

Then some positive colour has a triangle, or there is a `0`-homogeneous set of size `κ`.

A node is encoded as a pair `(i, s)` where `s j = some (f j)` for `j < i` and `none` otherwise.
The proof does not need the "big node" pruning of the paper version: splitting is measured
against the whole family.

AI-assisted development. No novelty is claimed.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.FirstDifference

variable {ι A : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- The node of `f` at level `i`: the level and the initial segment below it. -/
def nodeOf (f : ι → Bool) (i : ι) : ι × (ι → Option Bool) :=
  (i, fun j => if j < i then some (f j) else none)

omit [WellFoundedLT ι] in
theorem nodeOf_eq_iff {f g : ι → Bool} {i i' : ι} :
    nodeOf f i = nodeOf g i' ↔ i = i' ∧ ∀ j < i, f j = g j := by
  constructor
  · intro h
    have h1 : i = i' := congrArg Prod.fst h
    subst h1
    refine ⟨rfl, fun j hj => ?_⟩
    have h2 := congrFun (congrArg Prod.snd h) j
    simp only [nodeOf, hj, ite_true, Option.some.injEq] at h2
    exact h2
  · rintro ⟨rfl, h⟩
    simp only [nodeOf, Prod.mk.injEq, true_and]
    funext j
    split_ifs with hj
    · rw [h j hj]
    · rfl

/-- The colour of a pair: `h` at the meet node, or `0` if the sequences coincide. -/
noncomputable def mcol (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ) (a b : A) : ℕ := by
  classical
  exact if hab : ∃ i, x a i ≠ x b i then h (nodeOf (x a) (wellFounded_lt.min _ hab)) else 0

theorem mcol_eq (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ) {a b : A} {i : ι}
    (hbelow : ∀ j < i, x a j = x b j) (hi : x a i ≠ x b i) :
    mcol x h a b = h (nodeOf (x a) i) := by
  classical
  have hex : ∃ i, x a i ≠ x b i := ⟨i, hi⟩
  have hmin : wellFounded_lt.min {i | x a i ≠ x b i} hex = i := by
    apply le_antisymm
    · exact not_lt.mp (wellFounded_lt.not_lt_min {i | x a i ≠ x b i} hi)
    · by_contra hlt
      exact (wellFounded_lt.min_mem {i | x a i ≠ x b i} hex) (hbelow _ (lt_of_not_ge hlt))
  simp only [mcol, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg (fun k => h (nodeOf (x a) k)) hmin

/-- `i` is a level where some member leaves the branch of `a` while agreeing with `a` below `i`. -/
def Split (x : A → ι → Bool) (a : A) (i : ι) : Prop :=
  ∃ b, (∀ j < i, x b j = x a j) ∧ x b i ≠ x a i

/-- Levels of positively coloured splitting nodes on the branch of `a`. -/
def posSplits (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ) (a : A) : Set ι :=
  {i | Split x a i ∧ h (nodeOf (x a) i) ≠ 0}

/-- A monochromatic positive triangle. -/
def HasTriangle (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ) : Prop :=
  ∃ (a b c : A) (n : ℕ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    mcol x h a b = n + 1 ∧ mcol x h a c = n + 1 ∧ mcol x h b c = n + 1

/-- Two positively coloured splitting nodes on one branch with the same colour give a triangle. -/
theorem triangle_of_posSplits (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ) (a : A)
    {i j : ι} (hij : i < j) (hi : i ∈ posSplits x h a) (hj : j ∈ posSplits x h a)
    (heq : h (nodeOf (x a) i) = h (nodeOf (x a) j)) : HasTriangle x h := by
  obtain ⟨⟨b, hb, hbi⟩, hpos⟩ := hi
  obtain ⟨⟨c, hc, hcj⟩, -⟩ := hj
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hca : ∀ k < i, x b k = x c k := fun k hk => (hb k hk).trans (hc k (hk.trans hij)).symm
  have hci : x b i ≠ x c i := by rw [hc i hij]; exact hbi
  have hnode : nodeOf (x b) i = nodeOf (x a) i := nodeOf_eq_iff.mpr ⟨rfl, hb⟩
  refine ⟨b, a, c, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hbi rfl
  · rintro rfl; exact hci rfl
  · rintro rfl; exact hcj rfl
  · rw [mcol_eq x h hb hbi, hnode, hn]
  · rw [mcol_eq x h hca hci, hnode, hn]
  · rw [mcol_eq x h (fun k hk => (hc k hk).symm) (Ne.symm hcj), ← heq, hn]

theorem posSplits_countable (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ)
    (hno : ¬ HasTriangle x h) (a : A) : (posSplits x h a).Countable := by
  refine MapsTo.countable_of_injOn (f := fun i => h (nodeOf (x a) i)) (t := univ)
    (fun _ _ => trivial) ?_ countable_univ
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hno (triangle_of_posSplits x h a hlt hi hj heq)).elim
  · rfl
  · exact (hno (triangle_of_posSplits x h a hgt hj hi heq.symm)).elim

/-- **Observation O3′.** Distinct binary sequences along a well-order whose countable sets of
levels are bounded, generating fewer than `κ` nodes, with `κ` regular: every meet-node
colouring has a monochromatic positive triangle or a `0`-homogeneous set of size `κ`. -/
theorem homogeneous_or_triangle (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (x : A → ι → Bool) (hx : Function.Injective x) (h : ι × (ι → Option Bool) → ℕ)
    (hbound : ∀ S : Set ι, S.Countable → ∃ d, ∀ i ∈ S, i < d)
    (hT : #(range fun p : A × ι => nodeOf (x p.1) p.2) < κ) (hA : κ ≤ #A) :
    (∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → mcol x h a b = 0) ∨ HasTriangle x h := by
  classical
  by_cases htri : HasTriangle x h
  · exact Or.inr htri
  left
  choose δ hδ using fun a => hbound _ (posSplits_countable x h htri a)
  let f : A → range fun p : A × ι => nodeOf (x p.1) p.2 :=
    fun a => ⟨nodeOf (x a) (δ a), ⟨(a, δ a), rfl⟩⟩
  obtain ⟨p, hp⟩ := infinite_pigeonhole_card f κ hA hκ.aleph0_le (by rwa [hκ.cof_ord])
  refine ⟨f ⁻¹' {p}, hp, fun a ha b hb hab => ?_⟩
  have hfab : nodeOf (x a) (δ a) = nodeOf (x b) (δ b) :=
    congrArg Subtype.val ((show f a = p from ha).trans (show f b = p from hb).symm)
  obtain ⟨hδab, hagree⟩ := nodeOf_eq_iff.mp hfab
  have hex : ∃ i, x a i ≠ x b i := by
    by_contra hall
    push Not at hall
    exact hab (hx (funext hall))
  let m := wellFounded_lt.min {i | x a i ≠ x b i} hex
  have hm : x a m ≠ x b m := wellFounded_lt.min_mem {i | x a i ≠ x b i} hex
  have hbelow : ∀ j < m, x a j = x b j := fun j hj => by
    by_contra hne
    exact wellFounded_lt.not_lt_min {i | x a i ≠ x b i} hne hj
  rw [mcol_eq x h hbelow hm]
  by_contra hpos
  have hmem : m ∈ posSplits x h a :=
    ⟨⟨b, fun j hj => (hbelow j hj).symm, Ne.symm hm⟩, hpos⟩
  have hmδ : m < δ a := hδ a m hmem
  exact hm (hagree m hmδ)

/-- Each positive color occurs at most once among splitting nodes on a
single branch, since two such nodes would make a triangle. -/
theorem posSplits_color_inj (x : A → ι → Bool)
    (h : ι × (ι → Option Bool) → ℕ) (hno : ¬ HasTriangle x h)
    (a : A) : Set.InjOn (fun i => h (nodeOf (x a) i)) (posSplits x h a) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hno (triangle_of_posSplits x h a hlt hi hj heq)).elim
  · rfl
  · exact (hno (triangle_of_posSplits x h a hgt hj hi heq.symm)).elim

/-- The signature records the side of the unique positive split of each
color, when that color occurs on the branch. Absent colors default to zero. -/
def bitSignature (x : A → ι → Bool) (h : ι × (ι → Option Bool) → ℕ)
    (a : A) : Set ℕ :=
  {n | ∃ i ∈ posSplits x h a, h (nodeOf (x a) i) = n ∧ x a i = true}

/-- No positive monochromatic triangles implies a proper coloring of the
entire positive-edge graph by subsets of the natural numbers. No height,
node-count, or cardinal arithmetic assumption is required. -/
theorem bitSignature_separates (x : A → ι → Bool)
    (h : ι × (ι → Option Bool) → ℕ) (hno : ¬ HasTriangle x h)
    {a b : A} (he : bitSignature x h a = bitSignature x h b) :
    mcol x h a b = 0 := by
  classical
  by_cases hex : ∃ i, x a i ≠ x b i
  · let i := wellFounded_lt.min {i | x a i ≠ x b i} hex
    have hi : x a i ≠ x b i := wellFounded_lt.min_mem {i | x a i ≠ x b i} hex
    have hbelow : ∀ j < i, x a j = x b j := fun j hj => by
      by_contra hne
      exact wellFounded_lt.not_lt_min {i | x a i ≠ x b i} hne hj
    have hn : nodeOf (x a) i = nodeOf (x b) i := nodeOf_eq_iff.mpr ⟨rfl, hbelow⟩
    rw [mcol_eq x h hbelow hi]
    by_contra hp
    have ha : i ∈ posSplits x h a :=
      ⟨⟨b, fun j hj => (hbelow j hj).symm, hi.symm⟩, hp⟩
    have hb : i ∈ posSplits x h b :=
      ⟨⟨a, hbelow, hi⟩, by rwa [← hn]⟩
    let n := h (nodeOf (x a) i)
    have hna : n ∈ bitSignature x h a ↔ x a i = true := by
      constructor
      · rintro ⟨j, hj, hjn, hbit⟩
        have hji : j = i := posSplits_color_inj x h hno a hj ha hjn
        simpa only [hji] using hbit
      · intro ht
        exact ⟨i, ha, rfl, ht⟩
    have hnb : n ∈ bitSignature x h b ↔ x b i = true := by
      constructor
      · rintro ⟨j, hj, hjn, hbit⟩
        have hji : j = i := posSplits_color_inj x h hno b hj hb
          (hjn.trans (congrArg h hn))
        simpa only [hji] using hbit
      · intro ht
        exact ⟨i, hb, (congrArg h hn).symm, ht⟩
    have hbits : x a i = true ↔ x b i = true :=
      hna.symm.trans ((show n ∈ bitSignature x h a ↔ n ∈ bitSignature x h b by rw [he]).trans hnb)
    cases hxa : x a i <;> cases hxb : x b i <;> simp_all
  · simp [mcol, hex]

/-- The actual pigeonhole threshold is the cofinality of the target
cardinal, not the cardinal itself. -/
theorem homogeneous_or_triangle_above_continuum_cof {J V : Type}
    [LinearOrder J] [WellFoundedLT J] (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (hcont : (2 : Cardinal.{0}) ^ ℵ₀ < κ.ord.cof)
    (x : V → J → Bool) (h : J × (J → Option Bool) → ℕ) (hV : κ ≤ #V) :
    (∃ B : Set V, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → mcol x h a b = 0) ∨
      HasTriangle x h := by
  classical
  by_cases htri : HasTriangle x h
  · exact Or.inr htri
  left
  have hsmall : #(Set ℕ) < κ.ord.cof := by
    rw [mk_set, mk_nat]
    exact hcont
  obtain ⟨s, hs⟩ := infinite_pigeonhole_card (bitSignature x h) κ hV hκ hsmall
  refine ⟨(bitSignature x h) ⁻¹' {s}, hs, fun a ha b hb _ => ?_⟩
  exact bitSignature_separates x h htri
    ((show bitSignature x h a = s from ha).trans (show bitSignature x h b = s from hb).symm)

/-- In particular no binary meet witness exists at any regular cardinal
strictly above the continuum. -/
theorem homogeneous_or_triangle_above_continuum {J V : Type}
    [LinearOrder J] [WellFoundedLT J] (κ : Cardinal.{0}) (hκ : κ.IsRegular)
    (hcont : (2 : Cardinal.{0}) ^ ℵ₀ < κ)
    (x : V → J → Bool) (h : J × (J → Option Bool) → ℕ) (hV : κ ≤ #V) :
    (∃ B : Set V, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → mcol x h a b = 0) ∨
      HasTriangle x h :=
  homogeneous_or_triangle_above_continuum_cof κ hκ.aleph0_le
    (by rw [hκ.cof_ord]; exact hcont) x h hV

end Erdos1168.FirstDifference

#print axioms Erdos1168.FirstDifference.nodeOf_eq_iff
#print axioms Erdos1168.FirstDifference.triangle_of_posSplits
#print axioms Erdos1168.FirstDifference.homogeneous_or_triangle

#print axioms Erdos1168.FirstDifference.bitSignature_separates
#print axioms Erdos1168.FirstDifference.homogeneous_or_triangle_above_continuum

#print axioms Erdos1168.FirstDifference.homogeneous_or_triangle_above_continuum_cof
