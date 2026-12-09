module

public import Erdos1218.HostExtraction
public import Erdos1218.ScheduledStick

/-! # Simultaneous masked extraction
One scheduled coloring handles κ many host graphs without using a
separate countable palette for each host. Each local requirement is
a pair of a due host and a due catalogue set.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR Erdos1168.RainbowClique

namespace Erdos1168.SimultaneousHost

variable {F : Set Req}

/-- Only earlier host indices and earlier contained requirements are
eligible at a vertex. Their product still has cardinal at most λ. -/
abbrev DuePair (index : F ↪ Vtx) (β : Vtx) : Type :=
  (Iio β : Set Vtx) × Erdos1168.Stick.Due index β

theorem duePair_le (index : F ↪ Vtx) (β : Vtx) :
    #(DuePair index β) ≤ ℵ_ ω := by
  have hi : #(Iio β) ≤ ℵ_ ω := by
    apply Order.lt_succ_iff.mp
    rw [succ_aleph_omega]
    exact mk_Iio_toType_lt β
  rw [mk_prod]
  simp only [Cardinal.lift_id]
  exact (mul_le_mul' hi (Erdos1168.Stick.mk_Due_le index β)).trans
    (mul_eq_self (aleph0_le_aleph ω)).le

noncomputable def pairSlot (index : F ↪ Vtx) (β : Vtx) :
    DuePair index β ↪ Slot :=
  ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact duePair_le index β)).some

def mask (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (β : Vtx) (p : DuePair index β) : Set Vtx :=
  p.2.1.1.1 ∩ {x | host p.1.1 s(x,β) ≠ 0}

abbrev Active (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (β : Vtx) (n : ℕ) : Type :=
  {p : DuePair index β // pairSlot index β p < cut n ∧
    Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0}) < #(mask index host β p)}

theorem active_le (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (β : Vtx) (n : ℕ) :
    #(Active index host β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective
    (f := fun p : Active index host β n =>
      (⟨pairSlot index β p.1,p.2.1⟩ : Iio (cut n)))
    (fun a b h => Subtype.ext ((pairSlot index β).injective (congrArg Subtype.val h)))

/-- The host tag is used only for choosing requirements; it is not
part of the positive edge color. Hence κ many hosts still use ω colors. -/
noncomputable def sharedSchedule (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ) :
    Erdos1168.ScheduledStick.Schedule where
  family β n := range (fun p : Active index host β n => mask index host β p.1)
  small β n := mk_range_le.trans (active_le index host β n)
  large β n := by
    rintro ⟨S,p,rfl⟩
    exact p.2.2
  below β n := by
    rintro ⟨S,p,rfl⟩
    exact fun x hx => p.1.2.2.2 hx.1

noncomputable def colour (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ) :
    Sym2 Vtx → ℕ :=
  Erdos1168.ScheduledStick.colouring (sharedSchedule index host)

/-- One active full mask forces a positive edge lying inside the
specified host, even though the chosen coloring serves all hosts. -/
theorem hits_full_pair (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (β : Vtx) (p : DuePair index β)
    (hfull : ℵ_ ω ≤ #(mask index host β p)) :
    ∃ x ∈ p.2.1.1.1, x < β ∧ host p.1.1 s(x,β) ≠ 0 ∧
      0 < colour index host s(x,β) := by
  obtain ⟨n,hn⟩ := exists_lt_cut (pairSlot index β p)
  let a : Active index host β n := ⟨p,hn,(succ_aleph_nat_lt n).trans_le hfull⟩
  let G := sharedSchedule index host
  let S : G.family β n := ⟨mask index host β p,mem_range_self a⟩
  obtain ⟨x,hxR,hxS⟩ := Erdos1168.ScheduledStick.R_meets G β n S
  have hxβ : x < β := Erdos1168.ScheduledStick.R_subset G β n hxR
  refine ⟨x,hxS.1,hxβ,hxS.2,?_⟩
  change 0 < Erdos1168.ScheduledStick.colouring G s(x,β)
  rw [Erdos1168.ScheduledStick.colouring_mk G hxβ]
  exact Erdos1168.ScheduledStick.edge_pos G hxR

/-- Zero in the host-filtered coloring means that no host edge has
survived in the region. No separate palette is allocated to the host. -/
def HostZero (c host : Sym2 Vtx → ℕ) (A : Set Vtx) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → host s(x,y) ≠ 0 → c s(x,y) = 0

theorem sparse_of_hostZero (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (A : Set Vtx) (i β : Vtx) (hi : i < β) (hβ : β ∈ A)
    (S : Erdos1168.Stick.Due index β) (hS : S.1.1 ⊆ A)
    (hz : HostZero (colour index host) (host i) A) :
    #(↥(S.1.1 ∩ {x | host i s(x,β) ≠ 0})) < ℵ_ ω := by
  by_contra! h
  obtain ⟨x,hx,hxβ,hhost,hpos⟩ := hits_full_pair index host β
    (⟨i,hi⟩,S) h
  exact (Nat.ne_of_gt hpos) (hz x (hS hx) β hβ hxβ.ne hhost)

/-- A full independent region of a host-filtered shared coloring
contains a large host-nonedge rectangle, relative to every stick
requirement in that region. This is simultaneous in κ many hosts. -/
theorem rectangle_of_hostZero (index : F ↪ Vtx) (host : Vtx → Sym2 Vtx → ℕ)
    (A : Set Vtx) (hA : #A = ℵ_ (ω+1)) (i : Vtx)
    (S : F) (hS : S.1.1 ⊆ A)
    (hz : HostZero (colour index host) (host i) A) :
    ∃ L R : Set Vtx, L ⊆ S.1.1 ∧ R ⊆ A ∧ #L = ℵ_ ω ∧ #R = ℵ_ (ω+1) ∧
      (∀ x ∈ L, ∀ y ∈ R, x < y) ∧
      ∀ x ∈ L, ∀ y ∈ R, host i s(x,y) = 0 := by
  classical
  have hbdd : ∃ a : Vtx, ∀ x ∈ S.1.1, x < a := by
    by_contra! hn
    have hc : IsCofinal S.1.1 := fun a => by
      obtain ⟨x,hx,hax⟩ := hn a
      exact ⟨x,hx,hax⟩
    have h := Order.cof_le hc
    rw [Ordinal.cof_toType, ← succ_aleph_omega,
      (isRegular_succ (aleph0_le_aleph ω)).cof_ord, S.1.2] at h
    exact (Order.lt_succ _).not_ge h
  obtain ⟨a,ha⟩ := hbdd
  let t := max i (max a (index S))
  let Y : Set Vtx := A ∩ Ioi t
  have hY : #Y = ℵ_ (ω+1) := by
    apply le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans hA.le)
    by_contra! h
    have hYle : #Y ≤ ℵ_ ω :=
      Order.lt_succ_iff.mp (h.trans_eq succ_aleph_omega.symm)
    have hinit : #(Iic t) ≤ ℵ_ ω := by
      apply Order.lt_succ_iff.mp
      rw [succ_aleph_omega]
      have h := mk_Iic_lt t (by rw [mk_Vtx,type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)
      rwa [mk_Vtx] at h
    have hcov : A ⊆ Y ∪ Iic t := by
      intro x hx
      by_cases ht : t < x
      · exact Or.inl ⟨hx,ht⟩
      · exact Or.inr (le_of_not_gt ht)
    have hbad := (mk_le_mk_of_subset hcov).trans
      ((mk_union_le _ _).trans ((add_le_add hYle hinit).trans
        (add_eq_self (aleph0_le_aleph ω)).le))
    rw [hA,← succ_aleph_omega] at hbad
    exact (Order.lt_succ _).not_ge hbad
  have ha' (x : Vtx) (hx : x ∈ S.1.1) : x < t ∨ x = t :=
    lt_or_eq_of_le ((ha x hx).le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have small (y : Vtx) (hy : y ∈ Y) :
      #(↥(S.1.1 ∩ {x | host i s(x,y) ≠ 0})) < ℵ_ ω := by
    let Q : Erdos1168.Stick.Due index y :=
      ⟨S,((le_max_right _ _).trans (le_max_right _ _)).trans_lt hy.2,
        fun x hx => ((ha x hx).trans_le ((le_max_left _ _).trans
          (le_max_right _ _))).trans hy.2⟩
    exact sparse_of_hostZero index host A i y ((le_max_left _ _).trans_lt hy.2)
      hy.1 Q hS hz
  obtain ⟨L,R,hL,hR,hLc,hRc,hzero⟩ :=
    HostExtraction.zero_rectangle_of_small_traces (host i) S.1.1 Y S.1.2 hY small
  refine ⟨L,R,hL,hR.trans inter_subset_left,hLc,hRc,?_,hzero⟩
  intro x hx y hy
  exact ((ha x (hL hx)).trans_le ((le_max_left _ _).trans
    (le_max_right _ _))).trans (hR hy).2

/-- For the full catalogue, the shared coloring cannot lose the
large-independent-set obstruction of any host in any full region. -/
theorem shared_reflects_of_full_catalogue (index : (Set.univ : Set Req) ↪ Vtx)
    (host : Vtx → Sym2 Vtx → ℕ) (i : Vtx) (A : Set Vtx)
    (hA : #A = ℵ_ (ω+1))
    (hit : ∀ B ⊆ A, #B = ℵ_ (ω+1) → ¬ ZeroOn (host i) B) :
    ¬ HostZero (colour index host) (host i) A := by
  classical
  intro hz
  have hered (S : Set Vtx) (hS : S ⊆ A) (h : ℵ_ ω < #S) :
      ¬ ZeroOn (host i) S := by
    apply hit S hS
    apply le_antisymm
    · exact (mk_set_le S).trans mk_Vtx.le
    · rw [← succ_aleph_omega]
      exact Order.succ_le_of_lt h
  obtain ⟨D,hDA,hD,hpool⟩ :=
    HostExtraction.large_neighbor_pool (host i) (aleph0_le_aleph ω) A hered
  have hout : ∃ y ∈ A, y ∉ D := by
    by_contra! h
    have hc := (mk_le_mk_of_subset h).trans hD
    rw [hA,← succ_aleph_omega] at hc
    exact (Order.lt_succ _).not_ge hc
  obtain ⟨y,hy,hyD⟩ := hout
  have hDc : #D = ℵ_ ω :=
    le_antisymm hD ((hpool y hy hyD).trans
      (mk_le_mk_of_subset
        (show HostExtraction.neighbors (host i) D y ⊆ D from fun _ h => h.1)))
  let S : (Set.univ : Set Req) := ⟨⟨D,hDc⟩,mem_univ _⟩
  have hbdd : ∃ a : Vtx, ∀ d ∈ D, d < a := by
    by_contra! hn
    have hcof : IsCofinal D := fun a => by
      obtain ⟨d,hd,had⟩ := hn a
      exact ⟨d,hd,had⟩
    have h := Order.cof_le hcof
    rw [Ordinal.cof_toType, ← succ_aleph_omega,
      (isRegular_succ (aleph0_le_aleph ω)).cof_ord, hDc] at h
    exact (Order.lt_succ _).not_ge h
  obtain ⟨a,ha⟩ := hbdd
  let t : Vtx := max i (max a (index S))
  have hβ : ∃ β ∈ A, t < β := by
    by_contra! hn
    have hle : #A ≤ #(Iic t) := mk_le_mk_of_subset fun b hb => hn b hb
    have hlt : #(Iic t) < ℵ_ (ω + 1) := by
      have := mk_Iic_lt t (by rw [mk_Vtx, type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)
      rwa [mk_Vtx] at this
    rw [hA] at hle
    exact hlt.not_ge hle
  obtain ⟨β,hβA,htβ⟩ := hβ
  let Q : Erdos1168.Stick.Due index β :=
    ⟨S,((le_max_right _ _).trans (le_max_right _ _)).trans_lt htβ,
      fun x hx => ((ha x hx).trans_le ((le_max_left _ _).trans
        (le_max_right _ _))).trans htβ⟩
  have hnot : β ∉ D := fun h =>
    ((ha β h).trans_le ((le_max_left _ _).trans
      (le_max_right _ _))).not_ge htβ.le
  have hfull : ℵ_ ω ≤ #(↥(Q.1.1 ∩ {x | host i s(x,β) ≠ 0})) :=
    (hpool β hβA hnot).trans (mk_le_mk_of_subset
      (show HostExtraction.neighbors (host i) D β ⊆
        Q.1.1 ∩ {x | host i s(x,β) ≠ 0} from fun _ h => ⟨h.1,h.2.2⟩))
  exact (sparse_of_hostZero index host A i β ((le_max_left _ _).trans_lt htβ)
    hβA Q hDA hz).not_ge hfull

/-- Under local SCH a single coloring simultaneously reflects every
prescribed host on every full region. The same countable palette is
used for all κ host graphs. -/
theorem simultaneous_extraction_of_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω+1))
    (host : Vtx → Sym2 Vtx → ℕ) :
    ∃ c : Sym2 Vtx → ℕ,
      (∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
        c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) ∧
      ∀ i A, #A = ℵ_ (ω+1) →
        (∀ B ⊆ A, #B = ℵ_ (ω+1) → ¬ ZeroOn (host i) B) →
        ¬ HostZero c (host i) A := by
  have hF : #(Set.univ : Set Req) ≤ #Vtx := by
    simpa using mk_Req_le_of_power_eq hpow
  obtain ⟨index⟩ := (Cardinal.le_def (Set.univ : Set Req) Vtx).mp hF
  exact ⟨colour index host,
    Erdos1168.ScheduledStick.no_triangle (sharedSchedule index host),
    shared_reflects_of_full_catalogue index host⟩

end Erdos1168.SimultaneousHost

#print axioms Erdos1168.SimultaneousHost.hits_full_pair
#print axioms Erdos1168.SimultaneousHost.sparse_of_hostZero
#print axioms Erdos1168.SimultaneousHost.rectangle_of_hostZero
#print axioms Erdos1168.SimultaneousHost.simultaneous_extraction_of_power_eq
