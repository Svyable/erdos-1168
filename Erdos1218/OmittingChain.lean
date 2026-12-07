module

public import Erdos1218.Caliber
public import Erdos1218.SignedSeparation

/-!
# An increasing cover by families which omit a countable pattern

An omitted pattern at each stage provides a row of the signed-separation
coloring. A large zero set would realize all its rows simultaneously.
This is a sufficient hypothesis for the original negative arrow.
-/

@[expose] public section

open Cardinal Set Erdos1168.SignedSeparation

namespace Erdos1168.Caliber

universe u

private theorem enumerate_support {I : Type u} (T : Set I) (hT : #T ≤ ℵ₀) :
    ∃ f : ℕ → Option I, ∀ x, x ∈ T ↔ ∃ n, f n = some x := by
  classical
  have ht : Countable T := by
    exact Cardinal.mk_le_aleph0_iff.mp hT
  letI : Encodable T := @Encodable.ofCountable T ht
  refine ⟨fun n => ((Encodable.decode n : Option T)).map Subtype.val, ?_⟩
  intro x
  constructor
  · intro hx
    let t : T := ⟨x, hx⟩
    exact ⟨Encodable.encode t, by simp [Encodable.encodek, t]⟩
  · rintro ⟨n, hn⟩
    cases he : (Encodable.decode n : Option T) with
    | none => simp [he] at hn
    | some t =>
      have htx : t.1 = x := Option.some.inj (by simpa only [he, Option.map_some] using hn)
      exact htx ▸ t.2

/-- The chain may contain more than `κ` total assignments in an individual
stage. Each stage must omit at least one countable partial assignment. -/
theorem negative_of_omitting_chain {I : Type u} (κ : Cardinal.{u})
    (F : κ.ord.ToType → Set (Set I)) (hmono : Monotone F)
    (hcover : ∀ B : Set I, ∃ v, B ∈ F v)
    (homit : ∀ v, ¬ Universal ℵ₀ (F v)) :
    ¬ CardinalCountableColorRamsey κ := by
  classical
  have missing (v : κ.ord.ToType) : ∃ D A : Set I, #D ≤ ℵ₀ ∧
      ∀ B ∈ F v, ¬ (∀ x ∈ D, x ∈ B ↔ x ∈ A) := by
    by_contra hn
    apply homit v
    intro D A hD
    by_contra hnone
    exact hn ⟨D, A, hD, fun B hB hag => hnone ⟨B, hB, hag⟩⟩
  choose D A hD omitted using missing
  let pos (v : κ.ord.ToType) := D v ∩ A v
  let neg (v : κ.ord.ToType) := D v \ A v
  have hp (v : κ.ord.ToType) : #(pos v) ≤ ℵ₀ :=
    (mk_le_mk_of_subset (show pos v ⊆ D v from inter_subset_left)).trans (hD v)
  have hn (v : κ.ord.ToType) : #(neg v) ≤ ℵ₀ :=
    (mk_le_mk_of_subset (show neg v ⊆ D v from fun _ ht => ht.1)).trans (hD v)
  choose p hpos using fun v => enumerate_support (pos v) (hp v)
  choose q hneg using fun v => enumerate_support (neg v) (hn v)
  apply negative_of_signed_enumerations κ p q
  · intro v i j t hi hj
    exact ((hneg v t).2 ⟨j, hj⟩).2 (((hpos v t).2 ⟨i, hi⟩).2)
  · intro S hS
    let B : Set I := {t | ∃ v ∈ S, t ∈ pos v}
    obtain ⟨β, hβ⟩ := hcover B
    have htail : ∃ γ ∈ S, β ≤ γ := by
      by_contra! h
      have hsmall := Erdos1218.EHR.mk_Iio_toType_lt β
      exact (not_le_of_gt hsmall) (by exact hS.symm.le.trans (mk_le_mk_of_subset (show S ⊆ Iio β from h)))
    obtain ⟨γ, hγ, hle⟩ := htail
    have hex : ∃ t ∈ neg γ, t ∈ B := by
      by_contra! h
      apply omitted γ B (hmono hle hβ)
      intro t ht
      exact ⟨fun hB => by
        by_contra ha
        exact h t ⟨ht, ha⟩ hB, fun ha => ⟨γ, hγ, ht, ha⟩⟩
    obtain ⟨t, ht, v, hv, hvt⟩ := hex
    obtain ⟨i, hi⟩ := (hpos v t).1 hvt
    obtain ⟨j, hj⟩ := (hneg γ t).1 ht
    have hne : v ≠ γ := by
      intro he
      subst v
      exact ht.2 hvt.2
    exact ⟨v, hv, γ, hγ, hne, i, j, t, hi, hj⟩

/-- Agreement with a partial binary pattern, represented by its domain
and its positive set. -/
def Agrees {I : Type u} (D A B : Set I) : Prop :=
  ∀ x ∈ D, x ∈ B ↔ x ∈ A

/-- Exact tail version of a failure of countable-pattern caliber.
For a regular initial ordinal, a small set of matching indices is
bounded, so this is equivalent to the usual cardinal formulation. -/
def TailPatternFailure {I : Type u} (κ : Cardinal.{u}) : Prop :=
  ∃ D A : κ.ord.ToType → Set I, (∀ v, #(D v) ≤ ℵ₀) ∧
    ∀ B : Set I, ∃ β, ∀ v, β ≤ v → ¬ Agrees (D v) (A v) B

/-- The missing-pattern condition is exactly a tail obstruction, not
just a sufficient construction. This equivalence needs no regularity
because the matching-index bound is stated in ordinal form. -/
theorem tail_pattern_failure_iff_chain {I : Type u} (κ : Cardinal.{u}) :
    TailPatternFailure (I := I) κ ↔
    ∃ F : κ.ord.ToType → Set (Set I), Monotone F ∧
      (∀ B : Set I, ∃ v, B ∈ F v) ∧
      (∀ v, ¬ Universal ℵ₀ (F v)) := by
  classical
  constructor
  · rintro ⟨D, A, hD, htail⟩
    let F (v : κ.ord.ToType) : Set (Set I) :=
      {B | ∀ w, v ≤ w → ¬ Agrees (D w) (A w) B}
    refine ⟨F, ?_, htail, ?_⟩
    · intro v w hv B hB t ht
      exact hB t (hv.trans ht)
    · intro v hv
      obtain ⟨B, hB, hmatch⟩ := hv (D v) (A v) (hD v)
      exact hB v le_rfl hmatch
  · rintro ⟨F, hmono, hcover, homit⟩
    have missing (v : κ.ord.ToType) : ∃ D A : Set I, #D ≤ ℵ₀ ∧
        ∀ B ∈ F v, ¬ Agrees D A B := by
      by_contra hn
      apply homit v
      intro D A hD
      by_contra hnone
      exact hn ⟨D, A, hD, fun B hB hag => hnone ⟨B, hB, hag⟩⟩
    choose D A hD hmiss using missing
    refine ⟨D, A, hD, ?_⟩
    intro B
    obtain ⟨v, hv⟩ := hcover B
    exact ⟨v, fun w hw => hmiss w B (hmono hw hv)⟩

/-- Small orbit saturation. A family of tests can be repeated on many
copies as long as the index order bounds the ranks of all copies.
The final premise says each countable cylinder has an unused copy.
The conclusion is the cylinder formulation of a closed nowhere-dense
cover of the countable-box cube: each stage is an intersection of
complements of cylinders and every cylinder has a subcylinder disjoint
from that stage. -/
theorem tail_failure_dense_copies {I J : Type u} (κ : Cardinal.{u})
    (e : J → I ↪ I)
    (hbound : ∀ f : J → κ.ord.ToType, ∃ v, ∀ j, f j ≤ v)
    (hfresh : ∀ D : Set I, #D ≤ ℵ₀ → ∃ j, Disjoint D (range (e j)))
    (h : TailPatternFailure (I := I) κ) :
    ∃ F : κ.ord.ToType → Set (Set I), Monotone F ∧
      (∀ B : Set I, ∃ v, B ∈ F v) ∧
      (∀ v, ∃ P Q : (J × κ.ord.ToType) → Set I,
        (∀ t, #(P t) ≤ ℵ₀) ∧
        F v = {B | ∀ t, v ≤ t.2 → ¬ Agrees (P t) (Q t) B}) ∧
      (∀ v (D A : Set I), #D ≤ ℵ₀ →
        ∃ E H : Set I, #E ≤ ℵ₀ ∧
          ∀ B, Agrees E H B → Agrees D A B ∧ B ∉ F v) := by
  classical
  obtain ⟨P, Q, hP, htail⟩ := h
  let F (v : κ.ord.ToType) : Set (Set I) :=
    {B | ∀ j w, v ≤ w → ¬ Agrees (P w) (Q w) ((e j) ⁻¹' B)}
  have hag (j : J) (w : κ.ord.ToType) (B : Set I) :
      Agrees ((e j) '' P w) ((e j) '' Q w) B ↔
        Agrees (P w) (Q w) ((e j) ⁻¹' B) := by
    constructor
    · intro h x hx
      exact (h _ ⟨x, hx, rfl⟩).trans
        ⟨fun ⟨y, hy, he⟩ => (e j).injective he ▸ hy, fun hy => ⟨x, hy, rfl⟩⟩
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (h y hy).trans
        ⟨fun hz => ⟨y, hz, rfl⟩, fun ⟨z, hz, he⟩ => (e j).injective he ▸ hz⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro v w hv B hB j t ht
    exact hB j t (hv.trans ht)
  · intro B
    choose rank hrank using fun j : J => htail ((e j) ⁻¹' B)
    obtain ⟨v, hv⟩ := hbound rank
    exact ⟨v, fun j w hw => hrank j w ((hv j).trans hw)⟩
  · intro v
    refine ⟨fun t => (e t.1) '' P t.2, fun t => (e t.1) '' Q t.2, ?_, ?_⟩
    · intro t
      exact (Cardinal.mk_image_le (f := (e t.1 : I → I)) (s := P t.2)).trans (hP t.2)
    · ext B
      constructor
      · intro hB t ht hm
        exact hB t.1 t.2 ht ((hag _ _ _).mp hm)
      · intro hB j w hw hm
        exact hB (j, w) hw ((hag _ _ _).mpr hm)
  · intro v D A hD
    obtain ⟨j, hj⟩ := hfresh D hD
    let E := D ∪ (e j) '' P v
    let H := (D ∩ A) ∪ (e j) '' (P v ∩ Q v)
    have hDc : D.Countable := Cardinal.mk_le_aleph0_iff.mp hD
    have hPc : (P v).Countable := Cardinal.mk_le_aleph0_iff.mp (hP v)
    have hcount : E.Countable := hDc.union (hPc.image (e j))
    refine ⟨E, H, Cardinal.mk_le_aleph0_iff.mpr hcount, ?_⟩
    intro B hB
    have hdis := Set.disjoint_left.mp hj
    constructor
    · intro x hx
      refine (hB x (Or.inl hx)).trans ?_
      constructor
      · rintro (ha | ⟨y, _, he⟩)
        · exact ha.2
        · exact (hdis hx ⟨y, he⟩).elim
      · exact fun ha => Or.inl ⟨hx, ha⟩
    · intro hmem
      apply hmem j v le_rfl
      intro x hx
      refine (hB (e j x) (Or.inr ⟨x, hx, rfl⟩)).trans ?_
      constructor
      · rintro (ha | ⟨y, hy, he⟩)
        · exact (hdis ha.1 ⟨x, rfl⟩).elim
        · exact (e j).injective he ▸ hy.2
      · exact fun ha => Or.inr ⟨x, ⟨hx, ha⟩, rfl⟩

/-- The tail formulation directly supplies the existing negative-arrow
theorem. -/
theorem negative_of_tail_pattern_failure {I : Type u} (κ : Cardinal.{u})
    (h : TailPatternFailure (I := I) κ) :
    ¬ CardinalCountableColorRamsey κ := by
  obtain ⟨F, hm, hc, ho⟩ := (tail_pattern_failure_iff_chain κ).mp h
  exact negative_of_omitting_chain κ F hm hc ho

/-- Assemble total assignments by choosing a member of a prescribed family
on each piece of a partition. The families themselves may be sets of
global assignments: only their restriction to the relevant piece matters. -/
def assemblePieces {I : Type u} (part : I → ℕ) (B : ℕ → Set I) : Set I :=
  {x | x ∈ B (part x)}

/-- The product of piecewise universal families is universal, even for
patterns whose countable supports meet infinitely many pieces. -/
theorem universal_piecewise_assembly {I : Type u} (part : I → ℕ)
    (F : ℕ → Set (Set I))
    (hF : ∀ n (D A : Set I), #D ≤ ℵ₀ →
      ∃ B ∈ F n, ∀ x ∈ D, part x = n → (x ∈ B ↔ x ∈ A)) :
    Universal ℵ₀ (range (fun f : ∀ n, F n =>
      assemblePieces part (fun n => (f n).1))) := by
  classical
  intro D A hD
  have hex (n : ℕ) : ∃ B : F n, ∀ x ∈ D, part x = n →
      (x ∈ B.1 ↔ x ∈ A) := by
    obtain ⟨B, hB, hmatch⟩ := hF n D A hD
    exact ⟨⟨B, hB⟩, hmatch⟩
  choose f hf using hex
  refine ⟨assemblePieces part (fun n => (f n).1), mem_range_self f, ?_⟩
  intro x hx
  exact hf (part x) x hx rfl

/-- A rank depending on a finite prefix of pieces is bounded on the
entire product of their chosen families whenever the finite choice
space has size less than the cofinality of the rank order.
The full assignment space need not have small density. -/
theorem prefix_rank_bound {I : Type u} (part : I → ℕ)
    (F : ℕ → Set (Set I)) (f0 : ∀ n, F n)
    (R : ℕ → Type u) [∀ n, LinearOrder (R n)]
    (rank : (n : ℕ) → Set I → R n)
    (hlocal : ∀ n (B C : Set I),
      (∀ x, part x ≤ n → (x ∈ B ↔ x ∈ C)) → rank n B = rank n C)
    (hsize : ∀ n, #((i : Fin (n + 1)) → F i.val) < Order.cof (R n)) :
    ∃ g : (n : ℕ) → R n, ∀ (f : ∀ n, F n) n,
      rank n (assemblePieces part (fun j => (f j).1)) ≤ g n := by
  classical
  have bound (n : ℕ) : ∃ t : R n, ∀ f : ∀ j, F j,
      rank n (assemblePieces part (fun j => (f j).1)) ≤ t := by
    let extend (a : (i : Fin (n + 1)) → F i.val) (j : ℕ) : F j :=
      if hj : j < n + 1 then a ⟨j, hj⟩ else f0 j
    let rf (a : (i : Fin (n + 1)) → F i.val) : R n :=
      rank n (assemblePieces part (fun j => (extend a j).1))
    have hrange : ∃ t : R n, ∀ a, rf a ≤ t := by
      by_contra! h
      have hcof : IsCofinal (range rf) := by
        intro t
        obtain ⟨a, ha⟩ := h t
        exact ⟨rf a, mem_range_self a, ha.le⟩
      exact (not_le_of_gt (hsize n)) ((Order.cof_le hcof).trans mk_range_le)
    obtain ⟨t, ht⟩ := hrange
    refine ⟨t, fun f => ?_⟩
    let a : (i : Fin (n + 1)) → F i.val := fun i => f i.val
    have he : rank n (assemblePieces part (fun j => (f j).1)) = rf a := by
      apply hlocal
      intro x hx
      have hj : part x < n + 1 := Nat.lt_succ_of_le hx
      simp only [assemblePieces, mem_setOf_eq, extend, dif_pos hj, a]
    rw [he]
    exact ht a
  choose g hg using bound
  exact ⟨g, fun f n => hg n f⟩

/-- If a proposed rank cover uses a cofinal family of bounds in the
eventual product order, a finite-prefix rank with small choice spaces
necessarily has a universal stage. This is an obstruction to the
omitting-chain strategy, not to the negative arrow itself. -/
theorem universal_stage_of_prefix_ranks {I K : Type u} (part : I → ℕ)
    (F : ℕ → Set (Set I)) (f0 : ∀ n, F n)
    (hF : ∀ n (D A : Set I), #D ≤ ℵ₀ →
      ∃ B ∈ F n, ∀ x ∈ D, part x = n → (x ∈ B ↔ x ∈ A))
    (R : ℕ → Type u) [∀ n, LinearOrder (R n)]
    (rank : (n : ℕ) → Set I → R n)
    (hlocal : ∀ n (B C : Set I),
      (∀ x, part x ≤ n → (x ∈ B ↔ x ∈ C)) → rank n B = rank n C)
    (hsize : ∀ n, #((i : Fin (n + 1)) → F i.val) < Order.cof (R n))
    (scale : K → (n : ℕ) → R n)
    (hcof : ∀ g : (n : ℕ) → R n, ∃ k N, ∀ n, N ≤ n → g n ≤ scale k n) :
    ∃ k, Universal ℵ₀ {B : Set I | ∃ N : ℕ, ∀ n, N ≤ n →
      rank n B ≤ scale k n} := by
  obtain ⟨g, hg⟩ := prefix_rank_bound part F f0 R rank hlocal hsize
  obtain ⟨k, N, hN⟩ := hcof g
  refine ⟨k, ?_⟩
  intro D A hD
  obtain ⟨B, hB, hmatch⟩ := universal_piecewise_assembly part F hF D A hD
  obtain ⟨f, rfl⟩ := hB
  exact ⟨_, ⟨N, fun n hn => (hg f n).trans (hN n hn)⟩, hmatch⟩

/-- A scale-array sufficiency theorem allowing genuinely overlapping
supports. Local matching indices only need to be bounded infinitely
often for each total assignment. The selected patterns must have a
common extension along each sufficiently late scale tail.
The scale hypothesis is tail domination of every vector, as follows
from strict eventual increase and eventual cofinality. -/
theorem tail_failure_of_coherent_scale_array {I : Type u} (κ : Cardinal.{u})
    (R : ℕ → Type u) [∀ n, LinearOrder (R n)]
    (base : (n : ℕ) → R n)
    (scale : κ.ord.ToType → (n : ℕ) → R n)
    (D A : (n : ℕ) → R n → Set I)
    (hD : ∀ n t, #(D n t) ≤ ℵ₀)
    (hscale : ∀ g : (n : ℕ) → R n, ∃ β, ∀ α, β ≤ α →
      ∃ M : ℕ, ∀ n, M ≤ n → g n < scale α n)
    (hcoherent : ∀ α, ∃ N : ℕ, ∃ C : Set I, ∀ n, N ≤ n →
      Agrees (D n (scale α n)) (A n (scale α n)) C)
    (hgood : ∀ (B : Set I) (M : ℕ), ∃ n, M ≤ n ∧ ∃ t : R n,
      ∀ s : R n, Agrees (D n s) (A n s) B → s ≤ t) :
    TailPatternFailure (I := I) κ := by
  classical
  choose N C hC using hcoherent
  let U (α : κ.ord.ToType) : Set I :=
    ⋃ n : {n : ℕ // N α ≤ n}, D n.val (scale α n.val)
  refine ⟨U, C, ?_, ?_⟩
  · intro α
    exact Cardinal.mk_le_aleph0_iff.mpr
      (Set.countable_iUnion (fun n : {n : ℕ // N α ≤ n} =>
        Cardinal.mk_le_aleph0_iff.mp (hD n.val (scale α n.val))))
  · intro B
    let good (n : ℕ) (t : R n) : Prop :=
      ∀ s : R n, Agrees (D n s) (A n s) B → s ≤ t
    have hex (n : ℕ) : ∃ t : R n, (∃ s, good n s) → good n t := by
      by_cases h : ∃ s, good n s
      · obtain ⟨t, ht⟩ := h
        exact ⟨t, fun _ => ht⟩
      · exact ⟨base n, fun h' => (h h').elim⟩
    choose g hg using hex
    obtain ⟨β, hβ⟩ := hscale g
    refine ⟨β, ?_⟩
    intro α hα hmatch
    obtain ⟨M, hM⟩ := hβ α hα
    obtain ⟨n, hn, t, ht⟩ := hgood B (max (N α) M)
    have hNn : N α ≤ n := (le_max_left _ _).trans hn
    have hMn : M ≤ n := (le_max_right _ _).trans hn
    have ha : Agrees (D n (scale α n)) (A n (scale α n)) B := by
      intro x hx
      have hu : x ∈ U α := Set.mem_iUnion.mpr ⟨⟨n, hNn⟩, hx⟩
      exact (hmatch x hu).trans (hC α n hNn x hx)
    exact (not_le_of_gt (hM n hMn)) (hg n ⟨t, ht⟩ _ ha)

/-- A single universal family with small local trace spaces rules out
the coherent scale-array criterion. The trace types need not consist
of literal restrictions: it suffices that a trace determines which
local patterns match. -/
theorem no_coherent_scale_array_of_small_traces {I : Type u} (κ : Cardinal.{u})
    (H : Set (Set I)) (hH : Universal ℵ₀ H)
    (R T : ℕ → Type u) [∀ n, LinearOrder (R n)]
    (base : (n : ℕ) → R n)
    (scale : κ.ord.ToType → (n : ℕ) → R n)
    (D A : (n : ℕ) → R n → Set I)
    (hD : ∀ n t, #(D n t) ≤ ℵ₀)
    (trace : (n : ℕ) → H → T n)
    (hsize : ∀ n, #(T n) < Order.cof (R n))
    (htrace : ∀ n (B C : H), trace n B = trace n C → ∀ t,
      Agrees (D n t) (A n t) B.1 ↔ Agrees (D n t) (A n t) C.1)
    (hscale : ∀ g : (n : ℕ) → R n, ∃ α M, ∀ n, M ≤ n → g n < scale α n)
    (hcoherent : ∀ α, ∃ N : ℕ, ∃ C : Set I, ∀ n, N ≤ n →
      Agrees (D n (scale α n)) (A n (scale α n)) C) :
    ∃ B ∈ H, ∃ M : ℕ, ∀ n, M ≤ n → ∀ t : R n,
      ∃ s : R n, t < s ∧ Agrees (D n s) (A n s) B := by
  classical
  let matchTrace (n : ℕ) (q : T n) (s : R n) : Prop :=
    ∃ B : H, trace n B = q ∧ Agrees (D n s) (A n s) B.1
  let bounded (n : ℕ) (q : T n) (t : R n) : Prop :=
    ∀ s, matchTrace n q s → s ≤ t
  let rank (n : ℕ) (q : T n) : R n :=
    if h : ∃ t, bounded n q t then h.choose else base n
  have hrank (n : ℕ) (q : T n) (h : ∃ t, bounded n q t) :
      bounded n q (rank n q) := by
    simp only [rank, dif_pos h]
    exact h.choose_spec
  have hbound (n : ℕ) : ∃ t : R n, ∀ q, rank n q ≤ t := by
    by_contra! h
    have hc : IsCofinal (range (rank n)) := by
      intro t
      obtain ⟨q, hq⟩ := h t
      exact ⟨rank n q, mem_range_self q, hq.le⟩
    exact (not_le_of_gt (hsize n)) ((Order.cof_le hc).trans mk_range_le)
  choose g hg using hbound
  obtain ⟨α, M, hM⟩ := hscale g
  obtain ⟨N, C, hC⟩ := hcoherent α
  let U : Set I := ⋃ n : {n : ℕ // N ≤ n}, D n.val (scale α n.val)
  have hU : #U ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr
    (Set.countable_iUnion (fun n : {n : ℕ // N ≤ n} =>
      Cardinal.mk_le_aleph0_iff.mp (hD n.val (scale α n.val))))
  obtain ⟨B, hB, hag⟩ := hH U C hU
  let b : H := ⟨B, hB⟩
  refine ⟨B, hB, max N M, ?_⟩
  intro n hn t
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnM : M ≤ n := (le_max_right _ _).trans hn
  have hmatch : Agrees (D n (scale α n)) (A n (scale α n)) B := by
    intro x hx
    have hu : x ∈ U := Set.mem_iUnion.mpr ⟨⟨n, hnN⟩, hx⟩
    exact (hag x hu).trans (hC n hnN x hx)
  have hnot : ¬ ∃ t, bounded n (trace n b) t := by
    intro h
    have hb := hrank n (trace n b) h (scale α n) ⟨b, rfl, hmatch⟩
    exact (not_le_of_gt (hM n hnM)) (hb.trans (hg n (trace n b)))
  by_contra! h
  apply hnot
  refine ⟨t, ?_⟩
  intro s hs
  obtain ⟨c, hc, hcs⟩ := hs
  by_contra hst
  exact h s (lt_of_not_ge hst) ((htrace n c b hc s).mp hcs)

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.negative_of_omitting_chain

#print axioms Erdos1168.Caliber.tail_pattern_failure_iff_chain
#print axioms Erdos1168.Caliber.tail_failure_dense_copies
#print axioms Erdos1168.Caliber.negative_of_tail_pattern_failure

#print axioms Erdos1168.Caliber.universal_piecewise_assembly
#print axioms Erdos1168.Caliber.prefix_rank_bound
#print axioms Erdos1168.Caliber.universal_stage_of_prefix_ranks

#print axioms Erdos1168.Caliber.tail_failure_of_coherent_scale_array

#print axioms Erdos1168.Caliber.no_coherent_scale_array_of_small_traces
