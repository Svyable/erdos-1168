module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Nat.Pairing

/-!
# First-difference colourings of branches through a product (Claim R, combinatorial core)

Formalizes the cardinal-arithmetic-free part of Claim R in
`research/GENERIC-TREE-OMEGA2.md` §4 (Svyable/erdos-1168, branch
`research/residual-case-audit`).

Let `X k` be types indexed by levels `k : ℕ`, with local colourings
`c k : Sym2 (X k) → ℕ`, and let `f : I → ∀ k, X k` be an injective family of branches.
Colour a pair `{a, b}` of distinct indices by the local colour at the first level `k` where
`f a` and `f b` differ, re-encoded so that positive colours from different levels never
collide: colour `0` stays `0`, and a positive local colour `c` at level `k` becomes
`Nat.pair k (c - 1) + 1`.

* `treeColoring_noPosTriangle`: if no `c k` has a monochromatic triangle of a positive colour,
  neither does the first-difference colouring.
* `nodeValues_isZeroHom`: if `A` is `0`-homogeneous, then at every node the set of values
  that `A` takes at the next level is `c k`-`0`-homogeneous.
* `mk_le_of_isZeroHom`: if every `c k`-`0`-homogeneous set has at most `λ` elements, every
  `0`-homogeneous set of the first-difference colouring has at most `(λ + 1) ^ ℵ₀` elements.

Because the re-encoding remembers the level, equal positive colours force equal first-difference
levels, so the triangle argument is shorter than the paper's.

AI-assisted development. No novelty is claimed; this is the standard tree-product shape.
-/

@[expose] public section

open Cardinal Set

universe u

namespace Erdos1168.TreeProduct

/-- A colouring of pairs has no triangle all of whose edges get the same positive colour. -/
def NoPosTriangle {Y : Type u} (col : Sym2 Y → ℕ) : Prop :=
  ∀ (n : ℕ) (x y z : Y), x ≠ y → x ≠ z → y ≠ z →
    col s(x, y) = n + 1 → col s(x, z) = n + 1 → col s(y, z) = n + 1 → False

/-- `A` is `0`-homogeneous for `col`. -/
def IsZeroHom {Y : Type u} (col : Sym2 Y → ℕ) (A : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0

/-- Re-encode the local colour `c` used at level `k`: `0` stays `0`, positive colours of
different levels are sent to disjoint sets of positive colours. -/
def code (k c : ℕ) : ℕ := if c = 0 then 0 else Nat.pair k (c - 1) + 1

theorem code_eq_zero {k c : ℕ} : code k c = 0 ↔ c = 0 := by
  unfold code; split_ifs with h <;> simp [h]

theorem code_eq_succ {k c n : ℕ} (h : code k c = n + 1) : c ≠ 0 ∧ Nat.pair k (c - 1) = n := by
  unfold code at h
  by_cases hc : c = 0
  · simp [hc] at h
  · simp only [hc, ↓reduceIte, Nat.add_right_cancel_iff] at h
    exact ⟨hc, h⟩

/-- Equal positive codes come from the same level and the same local colour. -/
theorem code_inj_of_succ {k k' c c' n : ℕ} (h : code k c = n + 1) (h' : code k' c' = n + 1) :
    k = k' ∧ c = c' := by
  obtain ⟨hc, hp⟩ := code_eq_succ h
  obtain ⟨hc', hp'⟩ := code_eq_succ h'
  have := Nat.pair_eq_pair.mp (hp.trans hp'.symm)
  exact ⟨this.1, by omega⟩

variable {X : ℕ → Type u}

open Classical in
/-- The first level where two branches differ (`0` if they are equal). -/
noncomputable def firstDiff (u v : ∀ k, X k) : ℕ :=
  if h : ∃ k, u k ≠ v k then Nat.find h else 0

theorem firstDiff_spec {u v : ∀ k, X k} (huv : u ≠ v) :
    u (firstDiff u v) ≠ v (firstDiff u v) ∧ ∀ j < firstDiff u v, u j = v j := by
  classical
  have h : ∃ k, u k ≠ v k := by
    by_contra h'
    exact huv (funext fun k => by_contra fun hk => h' ⟨k, hk⟩)
  have e : firstDiff u v = Nat.find h := by
    unfold firstDiff; simp only [h, ↓reduceDIte]
  rw [e]
  refine ⟨Nat.find_spec h, fun j hj => ?_⟩
  by_contra hne
  exact Nat.find_min h hj hne

/-- The first difference is characterized by disagreement there and agreement below. -/
theorem firstDiff_eq {u v : ∀ k, X k} {k : ℕ} (hk : u k ≠ v k) (hlt : ∀ j < k, u j = v j) :
    firstDiff u v = k := by
  have huv : u ≠ v := fun h => hk (h ▸ rfl)
  obtain ⟨h1, h2⟩ := firstDiff_spec huv
  rcases lt_trichotomy (firstDiff u v) k with h | h | h
  · exact absurd (hlt _ h) h1
  · exact h
  · exact absurd (h2 _ h) hk

theorem firstDiff_comm (u v : ∀ k, X k) : firstDiff u v = firstDiff v u := by
  by_cases huv : u = v
  · rw [huv]
  · obtain ⟨h1, h2⟩ := firstDiff_spec huv
    exact (firstDiff_eq (Ne.symm h1) fun j hj => (h2 j hj).symm).symm

/-- The colour of a pair of branches: the re-encoded local colour at the first difference. -/
noncomputable def fdColor (c : ∀ k, Sym2 (X k) → ℕ) (u v : ∀ k, X k) : ℕ :=
  code (firstDiff u v) (c (firstDiff u v) s(u (firstDiff u v), v (firstDiff u v)))

theorem fdColor_comm (c : ∀ k, Sym2 (X k) → ℕ) (u v : ∀ k, X k) :
    fdColor c u v = fdColor c v u := by
  unfold fdColor
  rw [firstDiff_comm u v, Sym2.eq_swap]

/-- The first-difference colouring of the branch family `f`. -/
noncomputable def treeColoring {I : Type u} (c : ∀ k, Sym2 (X k) → ℕ) (f : I → ∀ k, X k) :
    Sym2 I → ℕ :=
  Sym2.lift ⟨fun a b => fdColor c (f a) (f b), fun a b => fdColor_comm c (f a) (f b)⟩

theorem treeColoring_mk {I : Type u} (c : ∀ k, Sym2 (X k) → ℕ) (f : I → ∀ k, X k) (a b : I) :
    treeColoring c f s(a, b) = fdColor c (f a) (f b) := rfl

/-- **No positive triangles.** If no local colouring has a positive monochromatic triangle,
the first-difference colouring of an injective family of branches has none either. -/
theorem treeColoring_noPosTriangle {I : Type u} (c : ∀ k, Sym2 (X k) → ℕ)
    (hc : ∀ k, NoPosTriangle (c k)) (f : I → ∀ k, X k) (hf : Function.Injective f) :
    NoPosTriangle (treeColoring c f) := by
  intro n a b d hab had hbd h1 h2 h3
  rw [treeColoring_mk] at h1 h2 h3
  unfold fdColor at h1 h2 h3
  obtain ⟨e12, c12⟩ := code_inj_of_succ h1 h2
  obtain ⟨e13, c13⟩ := code_inj_of_succ h1 h3
  obtain ⟨hpos, -⟩ := code_eq_succ h1
  set k := firstDiff (f a) (f b) with hk
  have sab := (firstDiff_spec (hf.ne hab)).1
  have sad := (firstDiff_spec (hf.ne had)).1
  have sbd := (firstDiff_spec (hf.ne hbd)).1
  rw [← hk] at sab
  rw [← e12] at sad c12
  rw [← e13] at sbd c13
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  exact hc k m _ _ _ sab sad sbd hm (c12 ▸ hm) (c13 ▸ hm)

/-- The values that the branches of `A` through the node `u ↾ k` take at level `k`. -/
def nodeValues {I : Type u} (f : I → ∀ k, X k) (A : Set I) (u : ∀ k, X k) (k : ℕ) :
    Set (X k) :=
  {x | ∃ a ∈ A, (∀ j < k, f a j = u j) ∧ f a k = x}

theorem nodeValues_congr {I : Type u} (f : I → ∀ k, X k) (A : Set I) {u v : ∀ k, X k} {k : ℕ}
    (h : ∀ j < k, u j = v j) : nodeValues f A u k = nodeValues f A v k := by
  ext x
  constructor
  · rintro ⟨a, ha, hj, hx⟩
    exact ⟨a, ha, fun j hjk => (hj j hjk).trans (h j hjk), hx⟩
  · rintro ⟨a, ha, hj, hx⟩
    exact ⟨a, ha, fun j hjk => (hj j hjk).trans (h j hjk).symm, hx⟩

/-- **Node-wise homogeneity.** If `A` is `0`-homogeneous for the first-difference colouring,
then at every node the next-level values used by `A` form a `c k`-`0`-homogeneous set. -/
theorem nodeValues_isZeroHom {I : Type u} (c : ∀ k, Sym2 (X k) → ℕ) (f : I → ∀ k, X k)
    {A : Set I} (hA : IsZeroHom (treeColoring c f) A) (u : ∀ k, X k) (k : ℕ) :
    IsZeroHom (c k) (nodeValues f A u k) := by
  rintro x ⟨a, ha, hau, rfl⟩ y ⟨b, hb, hbu, rfl⟩ hxy
  have hab : a ≠ b := by rintro rfl; exact hxy rfl
  have hfd : firstDiff (f a) (f b) = k :=
    firstDiff_eq hxy fun j hj => (hau j hj).trans (hbu j hj).symm
  have h0 := hA a ha b hb hab
  rw [treeColoring_mk] at h0
  unfold fdColor at h0
  rw [hfd] at h0
  exact code_eq_zero.mp h0

open Classical in
/-- Encode an element of `s` into `Option L` by a fixed injection when `#s ≤ #L`. -/
noncomputable def enc {Y L : Type u} (s : Set Y) (x : Y) : Option L :=
  if h : x ∈ s ∧ #s ≤ #L then some ((Classical.choice (Cardinal.le_def _ _ |>.mp h.2)) ⟨x, h.1⟩)
  else none

theorem enc_injOn {Y L : Type u} {s : Set Y} (hs : #s ≤ #L) : InjOn (enc (L := L) s) s := by
  intro x hx y hy hxy
  have hx' : x ∈ s ∧ #s ≤ #L := ⟨hx, hs⟩
  have hy' : y ∈ s ∧ #s ≤ #L := ⟨hy, hs⟩
  simp only [enc, hx', hy', and_self, ↓reduceDIte, Option.some.injEq] at hxy
  exact congrArg Subtype.val (Function.Embedding.injective _ hxy)

/-- **Size of `0`-homogeneous sets.** If every `c k`-`0`-homogeneous set has at most `λ`
elements, every `0`-homogeneous set of the first-difference colouring of an injective family
of branches has at most `(λ + 1) ^ ℵ₀` elements. -/
theorem mk_le_of_isZeroHom {I : Type u} (c : ∀ k, Sym2 (X k) → ℕ) (f : I → ∀ k, X k)
    (hf : Function.Injective f) (lam : Cardinal.{u})
    (hloc : ∀ k (S : Set (X k)), IsZeroHom (c k) S → #S ≤ lam)
    {A : Set I} (hA : IsZeroHom (treeColoring c f) A) : #A ≤ (lam + 1) ^ ℵ₀ := by
  let L : Type u := lam.out
  have hL : #L = lam := Cardinal.mk_out lam
  let Φ : A → (ℕ → Option L) := fun a k => enc (nodeValues f A (f a) k) (f a k)
  have hΦ : Function.Injective Φ := by
    intro a b hab
    by_contra hne
    have hne' : f a ≠ f b := fun h => hne (Subtype.ext (hf h))
    obtain ⟨h1, h2⟩ := firstDiff_spec hne'
    set k := firstDiff (f a) (f b)
    have hS : nodeValues f A (f a) k = nodeValues f A (f b) k := nodeValues_congr f A h2
    have hk := congrFun hab k
    simp only [Φ] at hk
    rw [hS] at hk
    have hsz : #(nodeValues f A (f b) k) ≤ #L :=
      hL ▸ hloc k _ (nodeValues_isZeroHom c f hA _ k)
    refine h1 (enc_injOn hsz ?_ ?_ hk)
    · rw [← hS]; exact ⟨a, a.2, fun _ _ => rfl, rfl⟩
    · exact ⟨b, b.2, fun _ _ => rfl, rfl⟩
  calc #A ≤ #(ℕ → Option L) := Cardinal.mk_le_of_injective hΦ
    _ = (lam + 1) ^ ℵ₀ := by simp [hL]

end Erdos1168.TreeProduct

#print axioms Erdos1168.TreeProduct.code_inj_of_succ
#print axioms Erdos1168.TreeProduct.firstDiff_eq
#print axioms Erdos1168.TreeProduct.firstDiff_comm
#print axioms Erdos1168.TreeProduct.treeColoring_noPosTriangle
#print axioms Erdos1168.TreeProduct.nodeValues_isZeroHom
#print axioms Erdos1168.TreeProduct.mk_le_of_isZeroHom
