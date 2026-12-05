module

public import Erdos1218.EHR1168

/-!
# Erdős 1168 from stick at aleph omega

Candidate Lean formalization of the aleph-omega specialization of Garti,
Hayut and Shelah, *On a problem of Erdos and Hajnal*, Theorem 3.3,
https://arxiv.org/abs/2502.16625 (Sh:1249, version 2025-02-23, pp. 19–20).

The original EHR construction enumerates every requirement of size aleph omega.
Here we restrict the enumeration to a stick family meeting every full-size
set by containment. Reuse the original free-transversal lemma and cardinal
arithmetic lemmas. This is known conditional mathematics, not a ZFC solution.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.Stick

/-- A family of at most aleph_(omega+1) subsets of size aleph_omega,
one of which is contained in every full-size subset. -/
def Stick1168 : Prop :=
  ∃ F : Set Req, #F ≤ #Vtx ∧
    ∀ X : Set Vtx, #X = ℵ_ (ω + 1) → ∃ S : F, S.1.1 ⊆ X

section Construction

variable {F : Set Req}

/-- Requirements already listed before `β` and lying below `β`. -/
abbrev Due (index : F ↪ Vtx) (β : Vtx) : Type :=
  {S : F // index S < β ∧ S.1.1 ⊆ Iio β}

theorem mk_Due_le (index : F ↪ Vtx) (β : Vtx) : #(Due index β) ≤ ℵ_ ω := by
  have hinj : #(Due index β) ≤ #(Iio β) :=
    mk_le_of_injective (f := fun S : Due index β => (⟨index S.1, S.2.1⟩ : Iio β))
      fun S T h => Subtype.ext (index.injective (congrArg Subtype.val h))
  refine hinj.trans (Order.lt_succ_iff.mp ?_)
  rw [succ_aleph_omega]
  exact mk_Iio_toType_lt β

/-- Buckets of due requirements, each of size at most `ℵ_n`. -/
noncomputable def slotOf (index : F ↪ Vtx) (β : Vtx) : Due index β ↪ Slot :=
  ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact mk_Due_le index β)).some

abbrev Bucket (index : F ↪ Vtx) (β : Vtx) (n : ℕ) : Type :=
  {S : Due index β // slotOf index β S < cut n}

theorem mk_Bucket_le (index : F ↪ Vtx) (β : Vtx) (n : ℕ) :
    #(Bucket index β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective (f := fun S : Bucket index β n => (⟨slotOf index β S.1, S.2⟩ : Iio (cut n)))
    fun S T h => Subtype.ext ((slotOf index β).injective (congrArg Subtype.val h))

theorem exists_row_entry (index : F ↪ Vtx) (β : Vtx) (prev : ∀ x, x < β → Row x) (n : ℕ) :
    ∃ T : Set Vtx, #T ≤ ℵ_ (n : Ordinal) ∧
      (∀ S : Bucket index β n, (T ∩ S.1.1.1.1).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ backOf prev n x :=
  exists_free_transversal (aleph0_le_aleph _) (backOf prev n) (mk_backOf_le prev n)
    (mk_Bucket_le index β n) (fun S : Bucket index β n => S.1.1.1.1)
    (fun S => by rw [S.1.1.1.2]; exact succ_aleph_nat_lt n)

noncomputable def rowStep (index : F ↪ Vtx) (β : Vtx) (prev : ∀ x, x < β → Row x) : Row β :=
  fun n => ⟨(exists_row_entry index β prev n).choose ∩ Iio β,
    (mk_le_mk_of_subset inter_subset_left).trans (exists_row_entry index β prev n).choose_spec.1,
    inter_subset_right⟩

noncomputable def rows (index : F ↪ Vtx) : ∀ β : Vtx, Row β :=
  wellFounded_lt.fix (rowStep index)

/-- `R index β n`: the points joined to `β` with colour `n + 1` (unless a smaller colour
applies). -/
noncomputable def R (index : F ↪ Vtx) (β : Vtx) (n : ℕ) : Set Vtx := (rows index β n).1

theorem rows_eq (index : F ↪ Vtx) (β : Vtx) :
    rows index β = rowStep index β (fun x _ => rows index x) :=
  WellFounded.fix_eq wellFounded_lt (rowStep index) β

theorem R_subset (index : F ↪ Vtx) (β : Vtx) (n : ℕ) : R index β n ⊆ Iio β :=
  (rows index β n).2.2

theorem R_meets (index : F ↪ Vtx) (β : Vtx) (n : ℕ) (S : Bucket index β n) :
    (R index β n ∩ S.1.1.1.1).Nonempty := by
  unfold R
  rw [rows_eq]
  obtain ⟨x, hxT, hxS⟩ :=
    (exists_row_entry index β (fun x _ => rows index x) n).choose_spec.2.1 S
  exact ⟨x, ⟨hxT, S.1.2.2 hxS⟩, hxS⟩

theorem R_free (index : F ↪ Vtx) (β : Vtx) (n : ℕ) {x y : Vtx} (hx : x ∈ R index β n)
    (hy : y ∈ R index β n) (hxy : x ≠ y) : y ∉ R index x n := by
  have hxβ : x < β := R_subset index β n hx
  unfold R at hx hy ⊢
  rw [rows_eq] at hx hy
  have h := (exists_row_entry index β (fun x _ => rows index x) n).choose_spec.2.2
    x hx.1 y hy.1 hxy
  rwa [backOf, dif_pos hxβ] at h

/-! ### The colouring -/

/-- Colour of the pair `x < y`. -/
noncomputable def edge (index : F ↪ Vtx) (x y : Vtx) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ R index y n then Nat.find h + 1 else 0

noncomputable def colouring (index : F ↪ Vtx) : Sym2 Vtx → ℕ :=
  Sym2.lift ⟨fun x y => edge index (min x y) (max x y), fun x y => by
    simp only [min_comm x y, max_comm x y]⟩

theorem colouring_mk (index : F ↪ Vtx) {x y : Vtx} (hxy : x < y) :
    colouring index s(x, y) = edge index x y := by
  change edge index (min x y) (max x y) = _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]

theorem mem_R_of_edge (index : F ↪ Vtx) {x y : Vtx} {n : ℕ} (h : edge index x y = n + 1) :
    x ∈ R index y n := by
  classical
  unfold edge at h
  split at h
  · rename_i hex
    have hn : Nat.find hex = n := by omega
    exact hn ▸ Nat.find_spec hex
  · omega

theorem edge_pos (index : F ↪ Vtx) {x y : Vtx} {n : ℕ} (h : x ∈ R index y n) :
    0 < edge index x y := by
  classical
  have hex : ∃ n, x ∈ R index y n := ⟨n, h⟩
  unfold edge
  rw [dif_pos hex]
  omega

/-- No triangle `x < y < z` with all three edges of colour `n + 1`. -/
theorem no_sorted_triangle (index : F ↪ Vtx) {x y z : Vtx} {n : ℕ} (hxy : x < y)
    (hyz : y < z) (h₁ : colouring index s(x, y) = n + 1)
    (h₂ : colouring index s(x, z) = n + 1) (h₃ : colouring index s(y, z) = n + 1) : False := by
  rw [colouring_mk index hxy] at h₁
  rw [colouring_mk index (hxy.trans hyz)] at h₂
  rw [colouring_mk index hyz] at h₃
  exact R_free index z n (mem_R_of_edge index h₃) (mem_R_of_edge index h₂) hxy.ne'
    (mem_R_of_edge index h₁)

theorem no_triangle (index : F ↪ Vtx) (n : ℕ) (x y z : Vtx) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₁ : colouring index s(x, y) = n + 1)
    (h₂ : colouring index s(x, z) = n + 1) (h₃ : colouring index s(y, z) = n + 1) : False := by
  have key : ∀ a b c : Vtx, a < b → b < c →
      ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 Vtx)) = {s(x, y), s(x, z), s(y, z)} →
      False := by
    intro a b c hab hbc hset
    have hall : ∀ e ∈ ({s(x, y), s(x, z), s(y, z)} : Set (Sym2 Vtx)),
        colouring index e = n + 1 := by
      intro e he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [← hset] at hall
    exact no_sorted_triangle index hab hbc (hall _ (by simp)) (hall _ (by simp))
      (hall _ (by simp))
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

/-- Every set of size `ℵ_{ω+1}` contains a pair of positive colour. -/
theorem exists_positive (index : F ↪ Vtx)
    (hcover : ∀ X : Set Vtx, #X = ℵ_ (ω + 1) → ∃ S : F, S.1.1 ⊆ X)
    (X : Set Vtx) (hX : #X = ℵ_ (ω + 1)) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ 0 < colouring index s(x, y) := by
  obtain ⟨Sr, hSX⟩ := hcover X hX
  let S : Set Vtx := Sr.1.1
  have hS : #S = ℵ_ ω := Sr.1.2
  -- `S` is bounded, since `ℵ_ω < cf ω_{ω+1}`
  have hbdd : ∃ a : Vtx, ∀ s ∈ S, s < a := by
    by_contra! hn
    have hcof : IsCofinal S := fun a => by
      obtain ⟨s, hs, has⟩ := hn a
      exact ⟨s, hs, has⟩
    have h := Order.cof_le hcof
    rw [Ordinal.cof_toType, ← succ_aleph_omega, (isRegular_succ (aleph0_le_aleph ω)).cof_ord,
      hS] at h
    exact absurd h (not_le_of_gt (Order.lt_succ _))
  obtain ⟨a, ha⟩ := hbdd
  -- a vertex of `X` above `a` and above the index of `S`
  let t : Vtx := max a (index Sr)
  have hβ : ∃ β ∈ X, t < β := by
    by_contra! hn
    have hle : #X ≤ #(Iic t) := mk_le_mk_of_subset fun b hb => hn b hb
    have hlt : #(Iic t) < ℵ_ (ω + 1) := by
      have := mk_Iic_lt t (by rw [mk_Vtx, type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)
      rwa [mk_Vtx] at this
    rw [hX] at hle
    exact (not_le_of_gt hlt) hle
  obtain ⟨β, hβX, htβ⟩ := hβ
  let D : Due index β := ⟨Sr, (le_max_right _ _).trans_lt htβ,
    fun s hs => ((ha s hs).trans_le (le_max_left _ _)).trans htβ⟩
  obtain ⟨n, hn⟩ := exists_lt_cut (slotOf index β D)
  obtain ⟨x, hxR, hxS⟩ := R_meets index β n ⟨D, hn⟩
  have hxβ : x < β := R_subset index β n hxR
  refine ⟨x, hSX hxS, β, hβX, hxβ.ne, ?_⟩
  rw [colouring_mk index hxβ]
  exact edge_pos index hxR


end Construction

/-- Garti–Hayut–Shelah, Theorem 3.3, at aleph omega. -/
theorem negative_of_stick (hstick : Stick1168) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨F, hF, hcover⟩ := hstick
  obtain ⟨index⟩ := (Cardinal.le_def F Vtx).mp hF
  intro h
  obtain ⟨X, hX, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h (colouring index)
  · obtain ⟨x, hx, y, hy, hne, hpos⟩ := exists_positive index hcover X hcard
    exact (Nat.ne_of_gt hpos) (hX x hx y hy hne)
  · exact no_triangle index n x y z hxy hxz hyz h₁ h₂ h₃

/-- The classical power equality implies the required stick family. -/
theorem stick_of_req_le (hreq : #Req ≤ #Vtx) : Stick1168 := by
  refine ⟨Set.univ, ?_, ?_⟩
  · simpa using hreq
  · intro X hX
    obtain ⟨S, hSX, hS⟩ := le_mk_iff_exists_subset.mp
      (hX ▸ (aleph_lt_aleph.mpr (lt_add_one (ω : Ordinal.{0}))).le)
    exact ⟨⟨⟨S, hS⟩, Set.mem_univ _⟩, hSX⟩

end Erdos1168.Stick

#print axioms Erdos1168.Stick.negative_of_stick
#print axioms Erdos1168.Stick.stick_of_req_le
