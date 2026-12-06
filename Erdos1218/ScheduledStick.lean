module

public import Erdos1218.Stick

/-!
# Scheduled guessing: weaken the full-stick input to the row construction

Every requirement is local to its vertex and color, with only the size and
multiplicity needed by the already verified free-transversal lemma. No
global enumeration of aleph-omega subsets is required. The implication from
ordinary stick is proved below. No model separating the existential
principles is asserted. See research/WEAKER-HYPOTHESES.md.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.ScheduledStick

structure Schedule where
  family : Vtx → ℕ → Set (Set Vtx)
  small : ∀ β n, #(family β n) ≤ ℵ_ (n : Ordinal)
  large : ∀ β n (S : family β n), Order.succ (ℵ_ (n : Ordinal)) < #S.1
  below : ∀ β n (S : family β n), S.1 ⊆ Iio β

def Covers (G : Schedule) : Prop :=
  ∀ X : Set Vtx, #X = ℵ_ (ω + 1) →
    ∃ β ∈ X, ∃ n : ℕ, ∃ S : G.family β n, S.1 ⊆ X

theorem exists_row_entry (G : Schedule) (β : Vtx)
    (prev : ∀ x, x < β → Row x) (n : ℕ) :
    ∃ T : Set Vtx, #T ≤ ℵ_ (n : Ordinal) ∧
      (∀ S : G.family β n, (T ∩ S.1).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ backOf prev n x :=
  exists_free_transversal (aleph0_le_aleph _) (backOf prev n) (mk_backOf_le prev n)
    (G.small β n) (fun S : G.family β n => S.1) (G.large β n)

noncomputable def rowStep (G : Schedule) (β : Vtx) (prev : ∀ x, x < β → Row x) : Row β :=
  fun n => ⟨(exists_row_entry G β prev n).choose ∩ Iio β,
    (mk_le_mk_of_subset inter_subset_left).trans (exists_row_entry G β prev n).choose_spec.1,
    inter_subset_right⟩

noncomputable def rows (G : Schedule) : ∀ β : Vtx, Row β :=
  wellFounded_lt.fix (rowStep G)

/-- `R G β n`: the points joined to `β` with colour `n + 1` (unless a smaller colour
applies). -/
noncomputable def R (G : Schedule) (β : Vtx) (n : ℕ) : Set Vtx := (rows G β n).1

theorem rows_eq (G : Schedule) (β : Vtx) :
    rows G β = rowStep G β (fun x _ => rows G x) :=
  WellFounded.fix_eq wellFounded_lt (rowStep G) β

theorem R_subset (G : Schedule) (β : Vtx) (n : ℕ) : R G β n ⊆ Iio β :=
  (rows G β n).2.2

theorem R_meets (G : Schedule) (β : Vtx) (n : ℕ) (S : G.family β n) :
    (R G β n ∩ S.1).Nonempty := by
  unfold R
  rw [rows_eq]
  obtain ⟨x, hxT, hxS⟩ :=
    (exists_row_entry G β (fun x _ => rows G x) n).choose_spec.2.1 S
  exact ⟨x, ⟨hxT, G.below β n S hxS⟩, hxS⟩

theorem R_free (G : Schedule) (β : Vtx) (n : ℕ) {x y : Vtx} (hx : x ∈ R G β n)
    (hy : y ∈ R G β n) (hxy : x ≠ y) : y ∉ R G x n := by
  have hxβ : x < β := R_subset G β n hx
  unfold R at hx hy ⊢
  rw [rows_eq] at hx hy
  have h := (exists_row_entry G β (fun x _ => rows G x) n).choose_spec.2.2
    x hx.1 y hy.1 hxy
  rwa [backOf, dif_pos hxβ] at h

/-! ### The colouring -/

/-- Colour of the pair `x < y`. -/
noncomputable def edge (G : Schedule) (x y : Vtx) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ R G y n then Nat.find h + 1 else 0

noncomputable def colouring (G : Schedule) : Sym2 Vtx → ℕ :=
  Sym2.lift ⟨fun x y => edge G (min x y) (max x y), fun x y => by
    simp only [min_comm x y, max_comm x y]⟩

theorem colouring_mk (G : Schedule) {x y : Vtx} (hxy : x < y) :
    colouring G s(x, y) = edge G x y := by
  change edge G (min x y) (max x y) = _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]

theorem mem_R_of_edge (G : Schedule) {x y : Vtx} {n : ℕ} (h : edge G x y = n + 1) :
    x ∈ R G y n := by
  classical
  unfold edge at h
  split at h
  · rename_i hex
    have hn : Nat.find hex = n := by omega
    exact hn ▸ Nat.find_spec hex
  · omega

theorem edge_pos (G : Schedule) {x y : Vtx} {n : ℕ} (h : x ∈ R G y n) :
    0 < edge G x y := by
  classical
  have hex : ∃ n, x ∈ R G y n := ⟨n, h⟩
  unfold edge
  rw [dif_pos hex]
  omega

/-- No triangle `x < y < z` with all three edges of colour `n + 1`. -/
theorem no_sorted_triangle (G : Schedule) {x y z : Vtx} {n : ℕ} (hxy : x < y)
    (hyz : y < z) (h₁ : colouring G s(x, y) = n + 1)
    (h₂ : colouring G s(x, z) = n + 1) (h₃ : colouring G s(y, z) = n + 1) : False := by
  rw [colouring_mk G hxy] at h₁
  rw [colouring_mk G (hxy.trans hyz)] at h₂
  rw [colouring_mk G hyz] at h₃
  exact R_free G z n (mem_R_of_edge G h₃) (mem_R_of_edge G h₂) hxy.ne'
    (mem_R_of_edge G h₁)

theorem no_triangle (G : Schedule) (n : ℕ) (x y z : Vtx) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₁ : colouring G s(x, y) = n + 1)
    (h₂ : colouring G s(x, z) = n + 1) (h₃ : colouring G s(y, z) = n + 1) : False := by
  have key : ∀ a b c : Vtx, a < b → b < c →
      ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 Vtx)) = {s(x, y), s(x, z), s(y, z)} →
      False := by
    intro a b c hab hbc hset
    have hall : ∀ e ∈ ({s(x, y), s(x, z), s(y, z)} : Set (Sym2 Vtx)),
        colouring G e = n + 1 := by
      intro e he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [← hset] at hall
    exact no_sorted_triangle G hab hbc (hall _ (by simp)) (hall _ (by simp))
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


theorem exists_positive (G : Schedule) (hcover : Covers G)
    (X : Set Vtx) (hX : #X = ℵ_ (ω + 1)) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ 0 < colouring G s(x, y) := by
  obtain ⟨β, hβ, n, S, hSX⟩ := hcover X hX
  obtain ⟨x, hxR, hxS⟩ := R_meets G β n S
  have hxβ : x < β := R_subset G β n hxR
  refine ⟨x, hSX hxS, β, hβ, hxβ.ne, ?_⟩
  rw [colouring_mk G hxβ]
  exact edge_pos G hxR

theorem negative_of_schedule (G : Schedule) (hcover : Covers G) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  intro h
  obtain ⟨X, hX, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h (colouring G)
  · obtain ⟨x, hx, y, hy, hne, hpos⟩ := exists_positive G hcover X hcard
    exact (Nat.ne_of_gt hpos) (hX x hx y hy hne)
  · exact no_triangle G n x y z hxy hxz hyz h₁ h₂ h₃

section FromStick

variable {F : Set Req}

noncomputable def ofIndex (index : F ↪ Vtx) : Schedule where
  family β n := range (fun S : Erdos1168.Stick.Bucket index β n => S.1.1.1.1)
  small β n := mk_range_le.trans (Erdos1168.Stick.mk_Bucket_le index β n)
  large β n := by
    rintro ⟨S, T, rfl⟩
    rw [T.1.1.1.2]
    exact succ_aleph_nat_lt n
  below β n := by
    rintro ⟨S, T, rfl⟩
    exact T.1.2.2

theorem ofIndex_covers (index : F ↪ Vtx)
    (hcover : ∀ X : Set Vtx, #X = ℵ_ (ω + 1) → ∃ S : F, S.1.1 ⊆ X) :
    Covers (ofIndex index) := by
  intro X hX
  obtain ⟨Sr, hSX⟩ := hcover X hX
  let S : Set Vtx := Sr.1.1
  have hS : #S = ℵ_ ω := Sr.1.2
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
  let D : Erdos1168.Stick.Due index β := ⟨Sr, (le_max_right _ _).trans_lt htβ,
    fun s hs => ((ha s hs).trans_le (le_max_left _ _)).trans htβ⟩
  obtain ⟨n, hn⟩ := exists_lt_cut (Erdos1168.Stick.slotOf index β D)
  let T : Erdos1168.Stick.Bucket index β n := ⟨D, hn⟩
  refine ⟨β, hβX, n, ⟨S, ⟨T, rfl⟩⟩, hSX⟩

end FromStick

theorem schedule_of_stick (hstick : Erdos1168.Stick.Stick1168) :
    ∃ G : Schedule, Covers G := by
  obtain ⟨F, hF, hcover⟩ := hstick
  obtain ⟨index⟩ := (Cardinal.le_def F Vtx).mp hF
  exact ⟨ofIndex index, ofIndex_covers index hcover⟩

/-- Each scheduled requirement may be thinned to the exact minimum
cardinality needed by the free-transversal theorem. -/
theorem exists_trim (G : Schedule) (β : Vtx) (n : ℕ) (S : G.family β n) :
    ∃ T : Set Vtx, T ⊆ S.1 ∧ #T = Order.succ (Order.succ (ℵ_ (n : Ordinal))) :=
  le_mk_iff_exists_subset.mp (Order.succ_le_of_lt (G.large β n S))

noncomputable def trim (G : Schedule) : Schedule where
  family β n := range (fun S : G.family β n => (exists_trim G β n S).choose)
  small β n := mk_range_le.trans (G.small β n)
  large β n := by
    rintro ⟨S, T, rfl⟩
    rw [(exists_trim G β n T).choose_spec.2]
    exact Order.lt_succ _
  below β n := by
    rintro ⟨S, T, rfl⟩
    exact (exists_trim G β n T).choose_spec.1.trans (G.below β n T)

theorem trim_covers (G : Schedule) (hG : Covers G) : Covers (trim G) := by
  intro X hX
  obtain ⟨β, hβ, n, S, hS⟩ := hG X hX
  refine ⟨β, hβ, n, ⟨(exists_trim G β n S).choose, ⟨S, rfl⟩⟩, ?_⟩
  exact (exists_trim G β n S).choose_spec.1.trans hS

theorem trim_cardinal (G : Schedule) (β : Vtx) (n : ℕ)
    (S : (trim G).family β n) :
    #S.1 = Order.succ (Order.succ (ℵ_ (n : Ordinal))) := by
  obtain ⟨S, T, rfl⟩ := S
  exact (exists_trim G β n T).choose_spec.2

end Erdos1168.ScheduledStick

#print axioms Erdos1168.ScheduledStick.negative_of_schedule
#print axioms Erdos1168.ScheduledStick.schedule_of_stick
#print axioms Erdos1168.ScheduledStick.trim_covers
#print axioms Erdos1168.ScheduledStick.trim_cardinal
