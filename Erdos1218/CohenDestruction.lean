module

public import Erdos1218.RadoReduction
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Independent club boxes and finite-prefix recovery

These are the pure combinatorial ingredients of the paper-level Cohen
destruction argument in research/COHEN-DESTRUCTION-RADO-SCALES.md.
Forcing semantics and cardinal preservation are not formalized here.
-/

@[expose] public section

open Cardinal Set
open Erdos1168.RadoReduction

namespace Erdos1168.CohenDestruction

/-- The third coordinate is in C, but the interval from the first to
the second coordinate contains no point of C (excluding the first
endpoint). C need not be a club for the independence conclusion. -/
def intervalIndependent {X : Type} [LinearOrder X] (C : Set X) :
    Set (Triple X) :=
  {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ∈ C ∧
    ∀ d ∈ C, p.1 < d → p.2.1 < d}

theorem intervalIndependent_independent {X : Type} [LinearOrder X] (C : Set X) :
    Independent (intervalIndependent C) := by
  intro p hp q hq he
  rcases he with h | h
  · exact (not_lt_of_ge h.2.2.2.le)
      (hq.2.2.2 p.2.2 hp.2.2.1 h.2.2.1)
  · exact (not_lt_of_ge h.2.2.2.le)
      (hp.2.2.2 q.2.2 hq.2.2.1 h.2.2.1)

/-- At a regular uncountable target, a full-sized family eventually in
coordinatewise independent sets has a full-sized subfamily independent
at every coordinate, provided every finite prefix has fewer possible
values than the target. This is the finite-exception recovery step. -/
theorem full_independent_of_eventual {A : Type} {X : ℕ → Type}
    (κ : Cardinal.{0}) (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (row : A → ∀ n, X n) (adj : ∀ n, X n → X n → Prop)
    (hirr : ∀ n x, ¬ adj n x x)
    (D : ∀ n, Set (X n))
    (hD : ∀ n x, x ∈ D n → ∀ y, y ∈ D n → ¬ adj n x y)
    (hprefix : ∀ N : ℕ, #(∀ n : Fin N, X n.1) < κ)
    (hA : κ ≤ #A)
    (hcap : ∀ a : A, ∃ N : ℕ, ∀ n, N ≤ n → row a n ∈ D n) :
    ∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ n,
      ¬ adj n (row a n) (row b n) := by
  classical
  choose N hN using hcap
  have hNsmall : #ℕ < κ.ord.cof := by
    rw [mk_nat, hκ.cof_ord]
    exact hω
  obtain ⟨m, hm⟩ := infinite_pigeonhole_card N κ hA hκ.aleph0_le hNsmall
  let T := N ⁻¹' ({m} : Set ℕ)
  have hT : κ ≤ #T := hm
  let pref (a : T) (n : Fin m) : X n.1 := row a.1 n.1
  have hps : #(∀ n : Fin m, X n.1) < κ.ord.cof := by
    rw [hκ.cof_ord]
    exact hprefix m
  obtain ⟨p, hp⟩ := infinite_pigeonhole_card pref κ hT hκ.aleph0_le hps
  let U := pref ⁻¹' {p}
  let B : Set A := Subtype.val '' U
  have hB : κ ≤ #B := by
    rw [show B = Subtype.val '' U from rfl, mk_image_eq Subtype.val_injective]
    exact hp
  refine ⟨B, hB, ?_⟩
  rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ n
  by_cases hn : m ≤ n
  · have haN : N a'.1 = m := a'.2
    have hbN : N b'.1 = m := b'.2
    exact hD n _ (hN a'.1 n (haN.symm ▸ hn)) _
      (hN b'.1 n (hbN.symm ▸ hn))
  · let i : Fin m := ⟨n, lt_of_not_ge hn⟩
    have ha : pref a' = p := ha'
    have hb : pref b' = p := hb'
    have he : row a'.1 n = row b'.1 n :=
      congrFun (ha.trans hb.symm) i
    rw [he]
    exact hirr n _

end Erdos1168.CohenDestruction

#print axioms Erdos1168.CohenDestruction.intervalIndependent_independent
#print axioms Erdos1168.CohenDestruction.full_independent_of_eventual
