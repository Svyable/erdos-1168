module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Shift-graph chromatic ideal via endpoint partitions

An oriented edge set is viewed as a collection of vertices in a directed
line graph. A proper shift colouring gives each original vertex its
incoming colour set. Conversely, labels by subsets of a colour index set
give a shift colouring by a distinguishing coordinate and one bit.

This is the classical directed-line-graph chromatic argument, isolated
for the cofinality/localization reduction in research/SHIFT-LOCALIZATION.md.
-/

@[expose] public section

open Set Cardinal

universe u

namespace Erdos1168.ShiftLocalization

variable {V C : Type u}

/-- Proper for the shift relation (head of the first arc = tail of the second).
For an edge set of increasing pairs, its undirected symmetrization is the
usual shift graph. -/
def ShiftProper (A : Set (V × V)) (f : A → C) : Prop :=
  ∀ e g : A, e.1.2 = g.1.1 → f e ≠ f g

def incoming (A : Set (V × V)) (f : A → C) (v : V) : Set C :=
  {c | ∃ e : A, e.1.2 = v ∧ f e = c}

/-- A proper colouring induces distinct incoming-colour labels on endpoints
of every arc. No linear order or cardinal arithmetic is needed. -/
theorem incoming_separates {A : Set (V × V)} {f : A → C} (hf : ShiftProper A f) :
    ∀ e : A, incoming A f e.1.1 ≠ incoming A f e.1.2 := by
  intro e he
  have hr : f e ∈ incoming A f e.1.2 := ⟨e, rfl, rfl⟩
  rw [← he] at hr
  obtain ⟨g, hg, hc⟩ := hr
  exact hf g e hg hc

/-- Distinct set labels have a coordinate of opposite membership. -/
theorem exists_distinguishing_bit {S T : Set C} (h : S ≠ T) :
    ∃ c : C, (c ∈ S ↔ c ∉ T) := by
  classical
  by_contra! hn
  apply h
  ext c
  specialize hn c
  tauto

/-- An endpoint labelling by subsets gives a shift colouring with one extra
bit. This direction works even for arbitrary oriented edge sets. -/
theorem proper_of_labels (A : Set (V × V)) (L : V → Set C)
    (hL : ∀ e : A, L e.1.1 ≠ L e.1.2) :
    ∃ f : A → C × Bool, ShiftProper A f := by
  classical
  choose d hd using fun e : A => exists_distinguishing_bit (hL e)
  let f : A → C × Bool := fun e => (d e, decide (d e ∈ L e.1.1))
  refine ⟨f, ?_⟩
  intro e g hj he
  have hc : d e = d g := congrArg Prod.fst he
  have hb : decide (d e ∈ L e.1.1) = decide (d g ∈ L g.1.1) :=
    congrArg Prod.snd he
  rw [← hc, ← hj] at hb
  have h := hd e
  by_cases hm : d e ∈ L e.1.1
  · have hn := h.mp hm
    simp [hm, hn] at hb
  · have ht : d e ∈ L e.1.2 := by
      by_contra hn
      exact hm (h.mpr hn)
    simp [hm, ht] at hb

/-- Every set of arcs crossing distinct labels is a chromatic-small set
(up to the harmless extra bit). -/
def crossing (L : V → Set C) : Set (V × V) :=
  {e | L e.1 ≠ L e.2}

theorem subset_crossing_of_proper {A : Set (V × V)} {f : A → C}
    (hf : ShiftProper A f) :
    A ⊆ crossing (incoming A f) :=
  fun e he => incoming_separates hf ⟨e, he⟩

theorem proper_crossing (L : V → Set C) :
    ∃ f : crossing L → C × Bool, ShiftProper (crossing L) f :=
  proper_of_labels (crossing L) L (fun e => e.2)

/-- The exact infinite-cardinal version: the two-element flag does not
change the number of available colours. -/
theorem proper_iff_endpoint_labels (A : Set (V × V)) (hC : ℵ₀ ≤ #C) :
    (∃ f : A → C, ShiftProper A f) ↔
      ∃ L : V → Set C, A ⊆ crossing L := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨incoming A f, subset_crossing_of_proper hf⟩
  · rintro ⟨L, hL⟩
    obtain ⟨f, hf⟩ := proper_of_labels A L (fun e => hL e.2)
    have hmk : #(C × Bool) ≤ #C := by
      have h2 : (2 : Cardinal.{u}) ≤ #C :=
        (show (2 : Cardinal.{u}) < ℵ₀ from by exact_mod_cast (natCast_lt_aleph0 (n := 2))).le.trans hC
      calc #(C × Bool) = #C * 2 := by simp [mk_prod, mk_bool]
        _ ≤ #C * #C := mul_le_mul' le_rfl h2
        _ = #C := mul_eq_self hC
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hmk
    exact ⟨emb ∘ f, fun e g hj he => hf e g hj (emb.injective he)⟩

/-- If a family of binary cuts is jointly independent, any endpoint label
that separates all of their crossing pairs distinguishes all binary
patterns. Here the finite/infinite cardinal bound is left to a separate
cardinal argument. -/
theorem independent_patterns_injective {I : Type u} (L : V → Set C)
    (cut : I → Set V) (realize : ∀ p : I → Bool, ∃ v : V,
      ∀ i, (v ∈ cut i ↔ p i = true))
    (refineCut : ∀ i v w, v ∈ cut i → w ∉ cut i → L v ≠ L w) :
    ∃ f : (I → Bool) → Set C, Function.Injective f := by
  classical
  choose v hv using realize
  refine ⟨L ∘ v, ?_⟩
  intro p q he
  funext i
  by_contra hn
  cases hp : p i <;> cases hq : q i
  · exact hn (hp.trans hq.symm)
  · have hqp : v q ∈ cut i := (hv q i).mpr hq
    have hpp : v p ∉ cut i := by
      rw [hv p i, hp]
      decide
    exact refineCut i (v q) (v p) hqp hpp he.symm
  · have hpp : v p ∈ cut i := (hv p i).mpr hp
    have hqp : v q ∉ cut i := by
      rw [hv q i, hq]
      decide
    exact refineCut i (v p) (v q) hpp hqp he
  · exact hn (hp.trans hq.symm)

end Erdos1168.ShiftLocalization

#print axioms Erdos1168.ShiftLocalization.proper_iff_endpoint_labels
#print axioms Erdos1168.ShiftLocalization.independent_patterns_injective
