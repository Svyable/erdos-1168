module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Infinitely-often localization reduces to one fixed infinite restriction

If each alphabet can encode a family indexed by all cofinal subsets of
the natural numbers, a family of slaloms capturing every row infinitely
often gives a family capturing every row on a single fixed cofinal set.
Projection does not enlarge any coordinate width. The proof is a
simultaneous diagonalization against all candidate restrictions.

See research/WEAK-LOCALIZATION-RESTRICTION.md.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.WeakLocalization

/-- Cofinal subsets of the natural numbers, with the cofinality condition
spelled out to avoid a choice of filter convention. -/
def InfiniteIndex := {I : Set ℕ // ∀ N : ℕ, ∃ n, N ≤ n ∧ n ∈ I}

variable {X : ℕ → Type} {A : Type}

def WeakCover (F : A → ∀ n, Set (X n)) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∀ N : ℕ, ∃ n, N ≤ n ∧ f n ∈ F a n

def RestrictionCover (F : A → ∀ n, Set (X n)) (I : InfiniteIndex) : Prop :=
  ∀ f : (∀ n, X n), ∃ a : A, ∀ n ∈ I.1, f n ∈ F a n

def projected (F : A → ∀ n, Set (X n))
    (decode : ∀ n, X n → InfiniteIndex → X n) :
    A × InfiniteIndex → ∀ n, Set (X n) :=
  fun a n => (fun x => decode n x a.2) '' F a.1 n

theorem projected_width (F : A → ∀ n, Set (X n))
    (decode : ∀ n, X n → InfiniteIndex → X n)
    (a : A × InfiniteIndex) (n : ℕ) :
    #(projected F decode a n) ≤ #(F a.1 n) :=
  mk_image_le

/-- If no infinite restriction worked, combine one counterexample for each
restriction into a single row. A weak hit set for that coded row is itself
one of the restrictions, contradicting its counterexample after projection. -/
theorem fixed_restriction_of_weak (F : A → ∀ n, Set (X n))
    (decode : ∀ n, X n → InfiniteIndex → X n)
    (hsurj : ∀ n, Function.Surjective (decode n))
    (hF : WeakCover F) :
    ∃ I : InfiniteIndex, RestrictionCover (projected F decode) I := by
  classical
  by_contra h
  have hbad (I : InfiniteIndex) :
      ∃ f : (∀ n, X n), ¬ ∃ a : A × InfiniteIndex,
        ∀ n ∈ I.1, f n ∈ projected F decode a n := by
    by_contra! hn
    exact h ⟨I, hn⟩
  choose f hf using hbad
  choose g hg using fun n => hsurj n (fun I => f I n)
  obtain ⟨a, ha⟩ := hF g
  let I : InfiniteIndex := ⟨{n | g n ∈ F a n}, ha⟩
  apply hf I
  refine ⟨(a, I), ?_⟩
  intro n hn
  exact ⟨g n, hn, congrFun (hg n) I⟩

theorem weak_of_restriction (F : A → ∀ n, Set (X n))
    (I : InfiniteIndex) (hF : RestrictionCover F I) : WeakCover F := by
  intro f
  obtain ⟨a, ha⟩ := hF f
  refine ⟨a, ?_⟩
  intro N
  obtain ⟨n, hn, hi⟩ := I.2 N
  exact ⟨n, hn, ha n hi⟩

def HasWeak (X : ℕ → Type) (width : ℕ → Cardinal.{0})
    (κ : Cardinal.{0}) : Prop :=
  ∃ (A : Type) (F : A → ∀ n, Set (X n)),
    #A ≤ κ ∧ (∀ a n, #(F a n) ≤ width n) ∧ WeakCover F

def HasRestriction (X : ℕ → Type) (width : ℕ → Cardinal.{0})
    (κ : Cardinal.{0}) : Prop :=
  ∃ (I : InfiniteIndex) (A : Type) (F : A → ∀ n, Set (X n)),
    #A ≤ κ ∧ (∀ a n, #(F a n) ≤ width n) ∧ RestrictionCover F I

/-- The family expands by at most the number of infinite subsets of ℕ.
At an infinite bound κ above this number, the size bound is unchanged. -/
theorem weak_iff_fixed_restriction (X : ℕ → Type)
    (width : ℕ → Cardinal.{0}) (κ : Cardinal.{0})
    (hκ : ℵ₀ ≤ κ) (hI : #InfiniteIndex ≤ κ)
    (decode : ∀ n, X n → InfiniteIndex → X n)
    (hsurj : ∀ n, Function.Surjective (decode n)) :
    HasWeak X width κ ↔ HasRestriction X width κ := by
  constructor
  · rintro ⟨A, F, hA, hsize, hF⟩
    obtain ⟨I, hrest⟩ := fixed_restriction_of_weak F decode hsurj hF
    refine ⟨I, A × InfiniteIndex, projected F decode, ?_, ?_, hrest⟩
    · simp only [mk_prod, lift_id]
      exact (mul_le_mul' hA hI).trans (mul_eq_self hκ).le
    · intro a n
      exact (projected_width F decode a n).trans (hsize a.1 n)
  · rintro ⟨I, A, F, hA, hsize, hF⟩
    exact ⟨A, F, hA, hsize, weak_of_restriction F I hF⟩

end Erdos1168.WeakLocalization

#print axioms Erdos1168.WeakLocalization.fixed_restriction_of_weak
#print axioms Erdos1168.WeakLocalization.weak_iff_fixed_restriction
