module

public import Erdos1218.CoordinateCollision
public import Mathlib.Logic.Encodable.Basic

/-!
# Signed separation: direct transfer to the negative partition relation

Enumerate the two disjoint signed parts of each row (none represents an
unused position). Split cross-collisions by the direction of the ordered
row pair. A monochromatic triangle would identify two opposite signs
in its middle row. This avoids shift-graph thinning altogether.
-/

@[expose] public section

open Cardinal Ordinal Set

universe u v

namespace Erdos1168.SignedSeparation

variable {V : Type u} {X : Type v}

def DisjointSigns (a b : V → ℕ → Option X) : Prop :=
  ∀ x i j t, a x i = some t → b x j = some t → False

def Cross (a b : V → ℕ → Option X) (i j : ℕ) (x y : V) : Prop :=
  ∃ t : X, a x i = some t ∧ b y j = some t

theorem disjoint_swap {a b : V → ℕ → Option X} (h : DisjointSigns a b) :
    DisjointSigns b a :=
  fun x i j t hi hj => h x j i t hj hi

theorem cross_triangle {a b : V → ℕ → Option X} (h : DisjointSigns a b)
    {i j : ℕ} {x y z : V} (hxy : Cross a b i j x y)
    (hxz : Cross a b i j x z) (hyz : Cross a b i j y z) : False := by
  obtain ⟨t, hxt, hyt⟩ := hxy
  obtain ⟨s, hxs, hzs⟩ := hxz
  obtain ⟨w, hyw, hzw⟩ := hyz
  have hts : t = s := Option.some.inj (hxt.symm.trans hxs)
  have hws : w = s := Option.some.inj (hzw.symm.trans hzs)
  exact h y i j t (hyw.trans (congrArg some (hws.trans hts.symm))) hyt

section Ordered

variable [LinearOrder V]

def directed (a b : V → ℕ → Option X) (i j : ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => Cross a b i j (min x y) (max x y), fun x y => by
    change Cross a b i j (min x y) (max x y) = Cross a b i j (min y x) (max y x)
    simp only [min_comm x y, max_comm x y]⟩

theorem directed_mk (a b : V → ℕ → Option X) (i j : ℕ) {x y : V}
    (hxy : x < y) : directed a b i j s(x, y) ↔ Cross a b i j x y := by
  change Cross a b i j (min x y) (max x y) ↔ _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]

theorem directed_triangle {a b : V → ℕ → Option X} (h : DisjointSigns a b)
    (i j : ℕ) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : directed a b i j s(x, y)) (h₂ : directed a b i j s(x, z))
    (h₃ : directed a b i j s(y, z)) : False := by
  have key : ∀ p q r : V, p < q → q < r →
      ({s(p,q), s(p,r), s(q,r)} : Set (Sym2 V)) =
        {s(x,y), s(x,z), s(y,z)} → False := by
    intro p q r hpq hqr he
    have hall : ∀ e ∈ ({s(x,y), s(x,z), s(y,z)} : Set (Sym2 V)),
        directed a b i j e := by
      intro e he'
      rcases he' with rfl | rfl | rfl <;> assumption
    rw [← he] at hall
    exact cross_triangle h
      ((directed_mk a b i j hpq).mp (hall _ (by simp)))
      ((directed_mk a b i j (hpq.trans hqr)).mp (hall _ (by simp)))
      ((directed_mk a b i j hqr).mp (hall _ (by simp)))
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact key x y z h1 h3 (by ext; simp)
  · exact key x z y h2 h3 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact key z x y h2 h1 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact key y x z h1 h2 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact key y z x h3 h2 (by ext; simp [Sym2.eq_swap]; tauto)
  · exact key z y x h3 h1 (by ext; simp [Sym2.eq_swap]; tauto)

def code (n : ℕ) : ℕ × ℕ × Bool :=
  (Encodable.decode n : Option (ℕ × ℕ × Bool)).getD (0, 0, false)

def indexed (a b : V → ℕ → Option X) (n : ℕ) : Sym2 V → Prop :=
  let c := code n
  if c.2.2 then directed b a c.2.1 c.1 else directed a b c.1 c.2.1

theorem indexed_triangle {a b : V → ℕ → Option X} (h : DisjointSigns a b)
    (n : ℕ) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : indexed a b n s(x,y)) (h₂ : indexed a b n s(x,z))
    (h₃ : indexed a b n s(y,z)) : False := by
  by_cases hc : (code n).2.2 = true
  · simp only [indexed, hc, if_true] at h₁ h₂ h₃
    exact directed_triangle (disjoint_swap h) (code n).2.1 (code n).1
      x y z hxy hxz hyz h₁ h₂ h₃
  · simp only [indexed, hc, if_false] at h₁ h₂ h₃
    exact directed_triangle h (code n).1 (code n).2.1
      x y z hxy hxz hyz h₁ h₂ h₃

theorem cross_detected {a b : V → ℕ → Option X} {i j : ℕ} {x y : V}
    (hxy : x ≠ y) (he : Cross a b i j x y) :
    ∃ n, indexed a b n s(x,y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨Encodable.encode (i, j, false), ?_⟩
    simpa [indexed, code, Encodable.encodek, directed_mk a b i j hlt] using he
  · refine ⟨Encodable.encode (i, j, true), ?_⟩
    rw [Sym2.eq_swap]
    have he' : Cross b a j i y x := by
      obtain ⟨t, ht, hu⟩ := he
      exact ⟨t, hu, ht⟩
    simpa [indexed, code, Encodable.encodek, directed_mk b a j i hgt] using he'

end Ordered

/-- Direct transfer for arbitrary cardinal and arbitrary signed universe:
no regularity, local cardinal arithmetic or uniform orientations needed. -/
theorem negative_of_signed_enumerations (κ : Cardinal.{u})
    (a b : κ.ord.ToType → ℕ → Option X) (h : DisjointSigns a b)
    (hsep : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ i j, Cross a b i j x y) :
    ¬ CardinalCountableColorRamsey κ := by
  apply CoordinateCollision.negative_of_cover κ (indexed a b) (indexed_triangle h)
  intro A hA
  obtain ⟨x, hx, y, hy, hxy, i, j, he⟩ := hsep A hA
  obtain ⟨n, hn⟩ := cross_detected hxy he
  exact ⟨n, x, hx, y, hy, hxy, hn⟩

end Erdos1168.SignedSeparation

#print axioms Erdos1168.SignedSeparation.cross_triangle
#print axioms Erdos1168.SignedSeparation.negative_of_signed_enumerations
