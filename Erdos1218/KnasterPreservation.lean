module

public import Erdos1218.FCDefs
public import Erdos1218.EngelkingKarlowicz

/-!
# The combinatorial core of "κ-Knaster forcing preserves a witness"

Forcing itself is not formalized. This file isolates the finite-pattern argument used in
PR #19 §2 (T2c of `research/PR19-LAMPORT-AUDIT.md`) and in step 7 of Theorem E1
(`research/EASTON-FULL-PRODUCT.md`), with the forcing relation abstracted:

* `Q` is a set of conditions with a compatibility relation `compat`;
* `forces p α` stands for "`p` forces `α ∈ Ȧ`", where `Ȧ` is a name for a set that is forced
  to be `0`-homogeneous for the ground colouring `col`;
* soundness: if `p`, `q` are compatible, `p` forces `α ∈ Ȧ`, `q` forces `β ∈ Ȧ` and `α ≠ β`,
  then `col s(α, β) = 0` (a common extension forces both into the homogeneous set, and
  colours of ground pairs are absolute).

If `Q` is `κ`-Knaster, there is no injective `κ`-indexed family of pairs `(p a, α a)` with
`p a` forcing `α a ∈ Ȧ`. In the forcing application such a family is obtained by choosing,
for each of `κ` elements of the generic set, a condition deciding it; regularity of `κ` and
preservation of `κ` are used there and are not part of this file. Triangle-freeness of the
positive colours is a statement about ground triples and needs no argument.

The second theorem instantiates `Q` with partial binary maps of domain size `≤ ν`, using the
Engelking–Karłowicz pigeonhole `knaster_of_card`.

AI-assisted development. No novelty is claimed for the argument.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.KnasterPreservation

/-- `κ`-Knaster: every family of at least `κ` conditions has a pairwise compatible
subfamily of size at least `κ`. -/
def IsKnaster (κ : Cardinal.{u}) {Q : Type u} (compat : Q → Q → Prop) : Prop :=
  ∀ (A : Type u) (p : A → Q), κ ≤ #A →
    ∃ B : Set A, κ ≤ #B ∧ ∀ a ∈ B, ∀ b ∈ B, compat (p a) (p b)

/-- **Combinatorial core of Knaster preservation.** A ground colouring with no
`0`-homogeneous set of size `κ`, a `κ`-Knaster condition set, and a sound forcing relation
for a homogeneous name: no injective `κ`-family of decided elements exists. -/
theorem no_large_forced_family (κ : Cardinal.{u}) {Q : Type u} (compat : Q → Q → Prop)
    (col : Sym2 κ.ord.ToType → ℕ)
    (hzero : ∀ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) → #A ≠ κ)
    (forces : Q → κ.ord.ToType → Prop)
    (hsound : ∀ p q α β, compat p q → forces p α → forces q β → α ≠ β → col s(α, β) = 0)
    (hK : IsKnaster κ compat)
    {A : Type u} (hA : κ ≤ #A) (p : A → Q) (α : A → κ.ord.ToType)
    (hα : Function.Injective α) (hf : ∀ a, forces (p a) (α a)) : False := by
  obtain ⟨B, hB, hcompat⟩ := hK A p hA
  have hle : #(α '' B) ≤ κ := by
    have h := mk_set_le (α '' B)
    rwa [mk_ord_toType] at h
  have hge : κ ≤ #(α '' B) := by rwa [mk_image_eq hα]
  refine hzero (α '' B) ?_ (le_antisymm hle hge)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact hsound _ _ _ _ (hcompat a ha b hb) (hf a) (hf b) hne

open EngelkingKarlowicz in
/-- Partial binary maps with domains of size `≤ ν` on an index set of size `≤ 2^(ν⁺)` form a
`κ`-Knaster condition set whenever `κ` is regular and `2^ν < κ` (Lemma K). -/
theorem isKnaster_partial_maps {I : Type u} (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν)
    (hκ : κ.IsRegular) (hlt : (2 : Cardinal.{u}) ^ ν < κ) (hI : #I ≤ 2 ^ Order.succ ν) :
    IsKnaster κ (fun p q : {p : I → Option Bool // #(dom p) ≤ ν} => Compatible p.1 q.1) :=
  fun _ p hA => knaster_of_card ν κ hν hκ hlt hI hA (fun a => (p a).1) (fun a => (p a).2)

open EngelkingKarlowicz in
/-- The two results combined: under the hypotheses of Lemma K, no injective `κ`-family of
partial maps of domain size `≤ ν` decides elements of a `0`-homogeneous name. -/
theorem no_large_forced_family_partial_maps {I : Type u} (ν κ : Cardinal.{u}) (hν : ℵ₀ ≤ ν)
    (hκ : κ.IsRegular) (hlt : (2 : Cardinal.{u}) ^ ν < κ) (hI : #I ≤ 2 ^ Order.succ ν)
    (col : Sym2 κ.ord.ToType → ℕ)
    (hzero : ∀ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) → #A ≠ κ)
    (forces : {p : I → Option Bool // #(dom p) ≤ ν} → κ.ord.ToType → Prop)
    (hsound : ∀ p q α β, Compatible p.1 q.1 → forces p α → forces q β → α ≠ β →
      col s(α, β) = 0)
    {A : Type u} (hA : κ ≤ #A) (p : A → {p : I → Option Bool // #(dom p) ≤ ν})
    (α : A → κ.ord.ToType) (hα : Function.Injective α) (hf : ∀ a, forces (p a) (α a)) :
    False :=
  no_large_forced_family κ _ col hzero forces hsound
    (isKnaster_partial_maps ν κ hν hκ hlt hI) hA p α hα hf

end Erdos1168.KnasterPreservation

#print axioms Erdos1168.KnasterPreservation.no_large_forced_family
#print axioms Erdos1168.KnasterPreservation.isKnaster_partial_maps
#print axioms Erdos1168.KnasterPreservation.no_large_forced_family_partial_maps
