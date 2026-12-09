module

public import Erdos1218.ScheduledStick

/-! # Slalom amalgamation of small guessing families
A bounded window of small requirements at each level is enough.
The global guessing input only needs infinitely many successful levels,
rather than one guessed set of size aleph omega.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.SlalomSmallStick

/-- Each row has at most aleph_n requirements at level n. All the
requirements in one row are bounded in the vertex order. -/
structure Data where
  window : Vtx → ℕ → Set (Set Vtx)
  small : ∀ r n, #(window r n) ≤ ℵ_ (n : Ordinal)
  large : ∀ r n (S : window r n), Order.succ (ℵ_ (n : Ordinal)) < #S.1
  bound : Vtx → Vtx
  below : ∀ r n (S : window r n), S.1 ⊆ Iio (bound r)

/-- A row is eventually useful to a full set, in the weak sense that
it has a contained requirement at arbitrarily late levels. -/
def Guesses (D : Data) : Prop :=
  ∀ A : Set Vtx, #A = ℵ_ (ω+1) →
    ∃ r : Vtx, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      ∃ S : D.window r n, S.1 ⊆ A

theorem mk_earlier_le (β : Vtx) : #(Iio β) ≤ ℵ_ ω := by
  apply Order.lt_succ_iff.mp
  rw [succ_aleph_omega]
  exact mk_Iio_toType_lt β

noncomputable def rowSlot (β : Vtx) : Iio β ↪ Slot :=
  ((Cardinal.le_def (Iio β) Slot).mp
    (by rw [mk_ord_toType]; exact mk_earlier_le β)).some

abbrev ActiveRow (D : Data) (β : Vtx) (n : ℕ) : Type :=
  {r : Iio β // rowSlot β r < cut n ∧ D.bound r.1 < β}

theorem active_le (D : Data) (β : Vtx) (n : ℕ) :
    #(ActiveRow D β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective
    (f := fun r : ActiveRow D β n =>
      (⟨rowSlot β r.1,r.2.1⟩ : Iio (cut n)))
    (fun a b h => Subtype.ext ((rowSlot β).injective (congrArg Subtype.val h)))

noncomputable def schedule (D : Data) : Erdos1168.ScheduledStick.Schedule where
  family β n := ⋃ r : ActiveRow D β n, D.window r.1.1 n
  small β n := by
    apply (mk_iUnion_le_mul _ (fun r : ActiveRow D β n => D.small r.1.1 n)).trans
    exact (mul_le_mul' (active_le D β n) le_rfl).trans
      (mul_eq_self (aleph0_le_aleph _)).le
  large β n := by
    intro S
    obtain ⟨r,hr⟩ := mem_iUnion.mp S.2
    exact D.large r.1.1 n ⟨S.1,hr⟩
  below β n := by
    intro S
    obtain ⟨r,hr⟩ := mem_iUnion.mp S.2
    exact fun x hx => (D.below r.1.1 n ⟨S.1,hr⟩ hx).trans r.2.2

/-- The key stronger conclusion: once a full A has a useful row,
every sufficiently late vertex, not just some vertex of A, receives
a positive edge from A below it. -/
theorem tail_hits (D : Data) (hD : Guesses D) (A : Set Vtx)
    (hA : #A = ℵ_ (ω+1)) :
    ∃ t : Vtx, ∀ β : Vtx, t < β →
      ∃ x ∈ A, x < β ∧
        0 < Erdos1168.ScheduledStick.colouring (schedule D) s(x,β) := by
  obtain ⟨r,hr⟩ := hD A hA
  let t := max r (D.bound r)
  refine ⟨t,?_⟩
  intro β hβ
  let q : Iio β := ⟨r,(le_max_left _ _).trans_lt hβ⟩
  obtain ⟨m,hm⟩ := exists_lt_cut (rowSlot β q)
  obtain ⟨n,hmn,S,hSA⟩ := hr m
  have hcut : cut m ≤ cut n := by
    by_contra! h
    have hsub : Iio (cut n) ⊆ Iio (cut m) := fun _ hx => hx.trans h
    have hcard := mk_le_mk_of_subset hsub
    rw [mk_Iio_cut,mk_Iio_cut] at hcard
    have hc := aleph_le_aleph.mp hcard
    have hn : n = m := le_antisymm (by exact_mod_cast hc) hmn
    subst n
    exact lt_irrefl _ h
  let a : ActiveRow D β n := ⟨q,hm.trans_le hcut,(le_max_right _ _).trans_lt hβ⟩
  let G := schedule D
  let T : G.family β n := ⟨S.1,mem_iUnion.mpr ⟨a,S.2⟩⟩
  obtain ⟨x,hxR,hxT⟩ := Erdos1168.ScheduledStick.R_meets G β n T
  have hxβ : x < β := Erdos1168.ScheduledStick.R_subset G β n hxR
  refine ⟨x,hSA hxT,hxβ,?_⟩
  change 0 < Erdos1168.ScheduledStick.colouring G s(x,β)
  rw [Erdos1168.ScheduledStick.colouring_mk G hxβ]
  exact Erdos1168.ScheduledStick.edge_pos G hxR

/-- Weak slalom guessing is sufficient for the full negative arrow. -/
theorem negative_of_slalom (D : Data) (hD : Guesses D) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω+1) : Cardinal.{0}) := by
  intro h
  let c := Erdos1168.ScheduledStick.colouring (schedule D)
  rcases h c with ⟨A,hzero,hA⟩ | ⟨n,x,y,z,hxy,hxz,hyz,h₁,h₂,h₃⟩
  · obtain ⟨t,ht⟩ := tail_hits D hD A hA
    have hβ : ∃ β ∈ A, t < β := by
      by_contra! hn
      have hle : #A ≤ #(Iic t) := mk_le_mk_of_subset fun b hb => hn b hb
      have hlt : #(Iic t) < ℵ_ (ω+1) := by
        have := mk_Iic_lt t (by rw [mk_Vtx,type_toType])
          (by rw [mk_Vtx]; exact aleph0_le_aleph _)
        rwa [mk_Vtx] at this
      rw [hA] at hle
      exact hlt.not_ge hle
    obtain ⟨β,hβA,hβt⟩ := hβ
    obtain ⟨x,hx,hxβ,hpos⟩ := ht β hβt
    exact (Nat.ne_of_gt hpos) (hzero x hx β hβA hxβ.ne)
  · exact Erdos1168.ScheduledStick.no_triangle (schedule D)
      n x y z hxy hxz hyz h₁ h₂ h₃

section UniversalBarrier

variable {X Y J : Type}

/-- A weak box hit requires infinitely many intersections with a sequence
of full-sized sets. -/
def WeakBoxHit (W : J → ℕ → Set X) : Prop :=
  ∀ B : ℕ → Set X, (∀ n, #(B n) = #X) →
    ∃ j : J, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ (W j n ∩ B n).Nonempty

def WeakPointHit (W : J → ℕ → Set X) : Prop :=
  ∀ f : ℕ → X, ∃ j : J, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ f n ∈ W j n

/-- Full-sized fibers encode arbitrary point sequences into full boxes.
This rules out treating universal box hitting as a weaker point
localization principle. -/
theorem point_hit_of_box_hit (π : X → Y)
    (hπ : ∀ y : Y, #(↥(π ⁻¹' {y})) = #X)
    (W : J → ℕ → Set X) (hW : WeakBoxHit W) :
    WeakPointHit (fun j n => π '' W j n) := by
  intro f
  obtain ⟨j,hj⟩ := hW (fun n => π ⁻¹' {f n}) (fun n => hπ (f n))
  refine ⟨j,?_⟩
  intro m
  obtain ⟨n,hmn,x,hxW,hxB⟩ := hj m
  exact ⟨n,hmn,x,hxW,hxB⟩

/-- Projection cannot increase the local cardinal width. -/
theorem projected_width (π : X → Y) (W : J → ℕ → Set X) (j : J) (n : ℕ) :
    #(↥(π '' W j n)) ≤ #(W j n) := by
  have he : π '' W j n = range (fun x : W j n => π x.1) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.1,x.2,rfl⟩
  rw [he]
  exact mk_range_le

/-- The easy reverse direction needs only that each box is nonempty. -/
theorem box_hit_of_point_hit (W : J → ℕ → Set X) (hW : WeakPointHit W)
    (B : ℕ → Set X) (hB : ∀ n, (B n).Nonempty) :
    ∃ j : J, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ (W j n ∩ B n).Nonempty := by
  choose f hf using hB
  obtain ⟨j,hj⟩ := hW f
  refine ⟨j,?_⟩
  intro m
  obtain ⟨n,hmn,hn⟩ := hj m
  exact ⟨n,hmn,f n,hn,hf n⟩

/-- Abstract form of the PCF barrier: a common eventual upper bound
for all local ordinal bounds yields a row escaping every window on
a tail. The PCF directedness input is deliberately a hypothesis. -/
theorem eventual_escape_of_directed_bounds
    (R : ℕ → Type) [∀ n, LinearOrder (R n)]
    (W : (j : J) → (n : ℕ) → Set (R n))
    (hb : ∀ j n, ∃ t : R n, ∀ x ∈ W j n, x < t)
    (hd : ∀ g : J → (n : ℕ) → R n, ∃ f : (n : ℕ) → R n,
      ∀ j, ∃ m : ℕ, ∀ n, m ≤ n → g j n ≤ f n) :
    ∃ f : (n : ℕ) → R n, ∀ j, ∃ m : ℕ,
      ∀ n, m ≤ n → f n ∉ W j n := by
  choose g hg using hb
  obtain ⟨f,hf⟩ := hd g
  refine ⟨f,?_⟩
  intro j
  obtain ⟨m,hm⟩ := hf j
  exact ⟨m,fun n hmn hmem => (hg j n (f n) hmem).not_ge (hm n hmn)⟩

end UniversalBarrier

end Erdos1168.SlalomSmallStick

#print axioms Erdos1168.SlalomSmallStick.tail_hits
#print axioms Erdos1168.SlalomSmallStick.negative_of_slalom

#print axioms Erdos1168.SlalomSmallStick.point_hit_of_box_hit
#print axioms Erdos1168.SlalomSmallStick.projected_width
#print axioms Erdos1168.SlalomSmallStick.box_hit_of_point_hit
#print axioms Erdos1168.SlalomSmallStick.eventual_escape_of_directed_bounds
