module

public import Erdos1218.Caliber
public import Erdos1218.CoordinateCollision

/-! # Right-side quotient geometry
The first lemma isolates the actual signed-extension barrier for
compressed stars. The second section separates pairwise compatibility
of right labels from the bounded-error removal needed for triangles.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RightOverlap

universe u

/-- Low-incidence signed labels force a full-sized independent set.
The relation need not be a graph or triangle-free. -/
theorem independent_of_small_signed_labels {I J V : Type u}
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hV : #V = Order.succ μ)
    (hJ : ℵ₀ ≤ #J) (hI : #I ≤ 2 ^ ((2 : Cardinal.{u}) ^ #J))
    (hsmall : 2 ^ #J ≤ μ)
    (P N : V → Set I) (hdis : ∀ v, Disjoint (P v) (N v))
    (hsize : ∀ v, #(↥(P v ∪ N v)) ≤ #J)
    (edge : V → V → Prop)
    (hlabel : ∀ x y, edge x y →
      ∃ i, (i ∈ P x ∧ i ∈ N y) ∨ (i ∈ N x ∧ i ∈ P y)) :
    ∃ S : Set V, #S = #V ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ edge x y := by
  obtain ⟨B,S,hS,hB⟩ := Caliber.simultaneous_extension hμ hV hJ hI hsmall
    (fun v => P v ∪ N v) P hsize
  refine ⟨S,hS,?_⟩
  intro x hx y hy he
  obtain ⟨i,hi | hi⟩ := hlabel x y he
  · have hb : i ∈ B := (hB x hx i (Or.inl hi.1)).mpr hi.1
    exact Set.disjoint_left.mp (hdis y) ((hB y hy i (Or.inr hi.2)).mp hb) hi.2
  · have hb : i ∈ B := (hB y hy i (Or.inl hi.2)).mpr hi.2
    exact Set.disjoint_left.mp (hdis x) ((hB x hx i (Or.inr hi.1)).mp hb) hi.1

section Ordered

variable {V : Type u} [LinearOrder V]

/-- A forward edge requires membership in the earlier vertex's right
set and an independent compatibility test on the two right labels. -/
def edgeOfRights (R : V → Set V) (ok : V → V → Prop) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => min x y < max x y ∧ max x y ∈ R (min x y) ∧
    ok (min x y) (max x y),
    fun x y => by
      change (min x y < max x y ∧ max x y ∈ R (min x y) ∧
        ok (min x y) (max x y)) =
        (min y x < max y x ∧ max y x ∈ R (min y x) ∧
        ok (min y x) (max y x))
      rw [min_comm x y, max_comm x y]⟩

theorem edgeOfRights_mk (R : V → Set V) (ok : V → V → Prop)
    {x y : V} (h : x < y) :
    edgeOfRights R ok s(x,y) ↔ y ∈ R x ∧ ok x y := by
  change (min x y < max x y ∧ max x y ∈ R (min x y) ∧
    ok (min x y) (max x y)) ↔ _
  rw [min_eq_left h.le, max_eq_right h.le]
  exact ⟨fun h' => h'.2, fun h' => ⟨h,h'⟩⟩

/-- It suffices to exclude a later vertex from the intersection of
compatible earlier right sets. Actual disjointness is unnecessary:
a club or a recursively selected full-sized set can remove bounded
intersections. -/
theorem right_triangle_free (R : V → Set V) (ok : V → V → Prop)
    (hcut : ∀ x y z : V, x < y → y < z → ok x y →
      z ∈ R x → z ∈ R y → False)
    (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : edgeOfRights R ok s(x,y)) (h₂ : edgeOfRights R ok s(x,z))
    (h₃ : edgeOfRights R ok s(y,z)) : False := by
  have key : ∀ p q r : V, p < q → q < r →
      ({s(p,q),s(p,r),s(q,r)} : Set (Sym2 V)) =
        {s(x,y),s(x,z),s(y,z)} → False := by
    intro p q r hpq hqr he
    have hall : ∀ e ∈ ({s(x,y),s(x,z),s(y,z)} : Set (Sym2 V)),
        edgeOfRights R ok e := by
      intro e hm
      rcases hm with rfl | rfl | rfl <;> assumption
    rw [← he] at hall
    exact hcut p q r hpq hqr
      ((edgeOfRights_mk R ok hpq).mp (hall _ (by simp))).2
      ((edgeOfRights_mk R ok (hpq.trans hqr)).mp (hall _ (by simp))).1
      ((edgeOfRights_mk R ok hqr).mp (hall _ (by simp))).1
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

end Ordered

/-- Transfer from right-set labels on a full-sized selected sequence.
The cutoff assumption is local to the selected sequence, while hitting
only needs to be checked for its full-sized subsets. -/
theorem negative_of_selected_right_labels (κ : Cardinal.{u})
    {V : Type u} [LinearOrder V]
    (e : κ.ord.ToType ↪ V) (he : StrictMono (e : κ.ord.ToType → V))
    (R : ℕ → V → Set V)
    (ok : ℕ → V → V → Prop)
    (hcut : ∀ n (x y z : κ.ord.ToType), e x < e y → e y < e z →
      ok n (e x) (e y) → e z ∈ R n (e x) → e z ∈ R n (e y) → False)
    (hhit : ∀ A : Set κ.ord.ToType, #A = κ →
      ∃ n x, x ∈ A ∧ ∃ y ∈ A, x < y ∧
        e y ∈ R n (e x) ∧ ok n (e x) (e y)) :
    ¬ CardinalCountableColorRamsey κ := by
  let R' (n : ℕ) (x : κ.ord.ToType) : Set κ.ord.ToType := e ⁻¹' R n (e x)
  let ok' (n : ℕ) (x y : κ.ord.ToType) := ok n (e x) (e y)
  apply CoordinateCollision.negative_of_cover κ (fun n => edgeOfRights (R' n) (ok' n))
  · intro n
    exact right_triangle_free (R' n) (ok' n)
      (fun x y z hxy hyz => hcut n x y z (he hxy) (he hyz))
  · intro A hA
    obtain ⟨n,x,hx,y,hy,hlt,hm,ho⟩ := hhit A hA
    exact ⟨n,x,hx,y,hy,hlt.ne,(edgeOfRights_mk (R' n) (ok' n) hlt).mpr ⟨hm,ho⟩⟩

end Erdos1168.RightOverlap

#print axioms Erdos1168.RightOverlap.independent_of_small_signed_labels
#print axioms Erdos1168.RightOverlap.right_triangle_free
#print axioms Erdos1168.RightOverlap.negative_of_selected_right_labels
