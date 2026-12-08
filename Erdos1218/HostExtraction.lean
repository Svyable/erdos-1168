module

public import Erdos1218.RainbowClique
public import Erdos1218.LocalArithmetic

/-! # Host-graph extraction at the successor of aleph omega
A masked variant of the EHR construction. The host need not be
triangle-free. Every selected positive edge is a host edge.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.HostExtraction

open Erdos1218.EHR Erdos1168.RainbowClique

/-- The positive neighbors of y inside D. -/
def neighbors {V : Type} (c : Sym2 V → ℕ) (D : Set V) (y : V) : Set V :=
  {x | x ∈ D ∧ x ≠ y ∧ c s(x,y) ≠ 0}

/-- Disjoint maximal independent pools furnish a single small anchor
set having many neighbors of each outside vertex. No triangle
hypothesis on the host is used. -/
theorem large_neighbor_pool {V : Type} (c : Sym2 V → ℕ)
    {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (A : Set V)
    (hit : ∀ S ⊆ A, μ < #S → ¬ ZeroOn c S) :
    ∃ D ⊆ A, #D ≤ μ ∧
      ∀ y ∈ A, y ∉ D → μ ≤ #(neighbors c D y) := by
  classical
  let J := μ.ord.ToType
  have localPool (R : Set V) (hR : R ⊆ A) :
      ∃ P ⊆ R, #P ≤ μ ∧ ∀ y ∈ R, y ∉ P →
        ∃ x ∈ P, x ≠ y ∧ c s(x,y) ≠ 0 := by
    obtain ⟨P,hP,hzero,hcover⟩ := exists_zero_cover c R
    refine ⟨P,hP,le_of_not_gt (fun h => hit P (hP.trans hR) h hzero),?_⟩
    intro y hy hout
    obtain ⟨x,hx,n,hn⟩ := hcover y hy hout
    exact ⟨x,hx,hn.2.1,fun h => Nat.succ_ne_zero n (hn.2.2.symm.trans h)⟩
  let rest (j : J) (p : ∀ i : J, i < j → Set V) :=
    A \ ⋃ i : Iio j, p i.1 i.2
  let step (j : J) (p : ∀ i : J, i < j → Set V) :=
    (localPool (rest j p) (fun _ h => h.1)).choose
  let P : J → Set V := wellFounded_lt.fix step
  have hp (j : J) : P j = step j (fun i _ => P i) :=
    WellFounded.fix_eq wellFounded_lt step j
  have spec (j : J) : P j ⊆ rest j (fun i _ => P i) ∧ #(P j) ≤ μ ∧
      ∀ y ∈ rest j (fun i _ => P i), y ∉ P j →
        ∃ x ∈ P j, x ≠ y ∧ c s(x,y) ≠ 0 := by
    have h := (localPool (rest j (fun i _ => P i)) (fun _ h => h.1)).choose_spec
    change step j (fun i _ => P i) ⊆ _ ∧ #(step j (fun i _ => P i)) ≤ μ ∧
      ∀ y ∈ _, y ∉ step j (fun i _ => P i) →
        ∃ x ∈ step j (fun i _ => P i), x ≠ y ∧ c s(x,y) ≠ 0 at h
    rwa [← hp j] at h
  have separate {i j : J} (h : i < j) {x : V} (hi : x ∈ P i) (hj : x ∈ P j) : False :=
    ((spec j).1 hj).2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  let D := ⋃ j, P j
  have hsize := mk_iUnion_le_mul P (fun j => (spec j).2.1)
  rw [show #J = μ from mk_ord_toType μ, mul_eq_self hμ] at hsize
  refine ⟨D,iUnion_subset fun j x hx => ((spec j).1 hx).1,hsize,?_⟩
  intro y hy hout
  have hex (j : J) : ∃ x ∈ P j, x ≠ y ∧ c s(x,y) ≠ 0 := by
    have hrest : y ∈ rest j (fun i _ => P i) := by
      refine ⟨hy,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hout (mem_iUnion.mpr ⟨i.1,hi⟩)
    exact (spec j).2.2 y hrest (fun h => hout (mem_iUnion.mpr ⟨j,h⟩))
  choose x hx hne hpos using hex
  let f (j : J) : neighbors c D y :=
    ⟨x j,mem_iUnion.mpr ⟨j,hx j⟩,hne j,hpos j⟩
  have hf : Function.Injective f := by
    intro i j eq
    have h : x i = x j := congrArg Subtype.val eq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (separate hij (hx i) (h.symm ▸ hx j)).elim
    · exact hij
    · exact (separate hij (hx j) (h ▸ hx i)).elim
  exact (mk_ord_toType μ).symm.le.trans (mk_le_of_injective hf)

/-- A masked bucket only includes requirements with a sufficiently
large intersection with the permitted predecessors. -/
abbrev MaskBucket (index : Req ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (n : ℕ) : Type :=
  {S : Bucket index β n // Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0}) <
    #(↥(S.1.1.1 ∩ M β))}

theorem exists_mask_entry (index : Req ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (prev : ∀ x, x < β → Row x) (n : ℕ) :
    ∃ T : Set Vtx, #T ≤ ℵ_ (n : Ordinal) ∧
      (∀ S : MaskBucket index M β n, (T ∩ S.1.1.1.1 ∩ M β).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ backOf prev n x := by
  have hcard : #(MaskBucket index M β n) ≤ ℵ_ (n : Ordinal) :=
    (mk_le_of_injective Subtype.val_injective).trans (mk_Bucket_le index β n)
  obtain ⟨T,hT,hmeet,hfree⟩ := exists_free_transversal
    (aleph0_le_aleph _) (backOf prev n) (mk_backOf_le prev n)
    hcard (fun S : MaskBucket index M β n => S.1.1.1.1 ∩ M β)
    (fun S => S.2)
  exact ⟨T,hT,fun S => by simpa only [inter_assoc] using hmeet S,hfree⟩

noncomputable def maskStep (index : Req ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (prev : ∀ x, x < β → Row x) : Row β :=
  fun n => ⟨(exists_mask_entry index M β prev n).choose ∩ M β ∩ Iio β,
    (mk_le_mk_of_subset (inter_subset_left.trans inter_subset_left)).trans
      (exists_mask_entry index M β prev n).choose_spec.1,
    inter_subset_right⟩

noncomputable def maskRows (index : Req ↪ Vtx) (M : Vtx → Set Vtx) : ∀ β, Row β :=
  wellFounded_lt.fix (maskStep index M)

noncomputable def MR (index : Req ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (n : ℕ) : Set Vtx := (maskRows index M β n).1

theorem maskRows_eq (index : Req ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) :
    maskRows index M β = maskStep index M β (fun x _ => maskRows index M x) :=
  WellFounded.fix_eq wellFounded_lt (maskStep index M) β

theorem MR_subset (index : Req ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ) :
    MR index M β n ⊆ Iio β := (maskRows index M β n).2.2

theorem MR_mask (index : Req ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ) :
    MR index M β n ⊆ M β := by
  unfold MR
  rw [maskRows_eq]
  exact fun _ h => h.1.2

theorem MR_meets (index : Req ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ)
    (S : MaskBucket index M β n) :
    (MR index M β n ∩ S.1.1.1.1).Nonempty := by
  unfold MR
  rw [maskRows_eq]
  obtain ⟨x,hxT,hxM⟩ :=
    (exists_mask_entry index M β (fun x _ => maskRows index M x) n).choose_spec.2.1 S
  exact ⟨x,⟨⟨hxT.1,hxM⟩,S.1.1.2.2 hxT.2⟩,hxT.2⟩

theorem MR_free (index : Req ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ)
    {x y : Vtx} (hx : x ∈ MR index M β n) (hy : y ∈ MR index M β n) (hne : x ≠ y) :
    y ∉ MR index M x n := by
  have hxβ : x < β := MR_subset index M β n hx
  unfold MR at hx hy ⊢
  rw [maskRows_eq] at hx hy
  have h := (exists_mask_entry index M β (fun x _ => maskRows index M x) n).choose_spec.2.2
    x hx.1.1 y hy.1.1 hne
  rwa [backOf,dif_pos hxβ] at h

/-- The masked construction meets any enumerated requirement that has
full-sized intersection with the permitted predecessors. -/
theorem meets_full_mask (index : Req ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (S : Due index β)
    (h : ℵ_ ω ≤ #(↥(S.1.1 ∩ M β))) :
    ∃ n, (MR index M β n ∩ S.1.1).Nonempty := by
  obtain ⟨n,hn⟩ := exists_lt_cut (slotOf index β S)
  exact ⟨n,MR_meets index M β n ⟨⟨S,hn⟩,(succ_aleph_nat_lt n).trans_le h⟩⟩

end Erdos1168.HostExtraction

#print axioms Erdos1168.HostExtraction.large_neighbor_pool
#print axioms Erdos1168.HostExtraction.MR_free
#print axioms Erdos1168.HostExtraction.meets_full_mask
