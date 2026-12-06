module

public import Erdos1218.FCDefs
public import Mathlib.Data.Nat.Find

/-!
# Least adjacency rather than first difference

A countable family of triangle-free relations suffices if every full-sized
set contains an edge of at least one relation. No prefix-tree condition is
needed. This file records the abstract coloring reduction, not the
existence of the required relations at aleph omega successor.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace Erdos1168.CoordinateCollision

noncomputable def colour {V : Type u} (adj : ℕ → Sym2 V → Prop)
    (e : Sym2 V) : ℕ := by
  classical
  exact if h : ∃ n, adj n e then Nat.find h + 1 else 0

theorem adj_of_colour {V : Type u} (adj : ℕ → Sym2 V → Prop)
    {e : Sym2 V} {n : ℕ} (h : colour adj e = n + 1) : adj n e := by
  classical
  unfold colour at h
  split at h
  · rename_i hex
    have hn : Nat.find hex = n := Nat.succ.inj h
    exact hn ▸ Nat.find_spec hex
  · exact (Nat.succ_ne_zero n h.symm).elim

theorem colour_pos {V : Type u} (adj : ℕ → Sym2 V → Prop)
    {e : Sym2 V} {n : ℕ} (h : adj n e) : 0 < colour adj e := by
  classical
  have hex : ∃ n, adj n e := ⟨n, h⟩
  unfold colour
  rw [dif_pos hex]
  exact Nat.zero_lt_succ _

theorem colour_zero_iff {V : Type u} (adj : ℕ → Sym2 V → Prop)
    (e : Sym2 V) : colour adj e = 0 ↔ ∀ n, ¬ adj n e := by
  classical
  constructor
  · intro hz n hn
    exact (Nat.ne_of_gt (colour_pos adj hn)) hz
  · intro hall
    have hnone : ¬ ∃ n, adj n e := fun ⟨n, hn⟩ => hall n hn
    unfold colour
    rw [dif_neg hnone]

/-- A countable cover by triangle-free relations yields the desired
negative relation if the union has no full-sized independent set. -/
theorem negative_of_cover (κ : Cardinal.{u})
    (adj : ℕ → Sym2 κ.ord.ToType → Prop)
    (htri : ∀ (n : ℕ) (x y z : κ.ord.ToType), x ≠ y → x ≠ z → y ≠ z →
      adj n s(x, y) → adj n s(x, z) → adj n s(y, z) → False)
    (hcover : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ (n : ℕ) (x : κ.ord.ToType), x ∈ A ∧
        ∃ y ∈ A, x ≠ y ∧ adj n s(x, y)) :
    ¬ CardinalCountableColorRamsey κ := by
  intro h
  obtain ⟨A, hA, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ :=
    h (colour adj)
  · obtain ⟨n, x, hx, y, hy, hne, he⟩ := hcover A hcard
    exact (Nat.ne_of_gt (colour_pos adj he)) (hA x hx y hy hne)
  · exact htri n x y z hxy hxz hyz
      (adj_of_colour adj h₁) (adj_of_colour adj h₂) (adj_of_colour adj h₃)

end Erdos1168.CoordinateCollision

#print axioms Erdos1168.CoordinateCollision.colour_zero_iff
#print axioms Erdos1168.CoordinateCollision.negative_of_cover
