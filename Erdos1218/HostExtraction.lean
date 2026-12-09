module

public import Erdos1218.RainbowClique
public import Erdos1218.LocalArithmetic
public import Erdos1218.Stick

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

section Catalogue

variable {F : Set Req}

/-- A masked bucket only includes requirements with a sufficiently
large intersection with the permitted predecessors. -/
abbrev MaskBucket (index : F ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (n : ℕ) : Type :=
  {S : Erdos1168.Stick.Bucket index β n // Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0}) <
    #(↥(S.1.1.1.1 ∩ M β))}

theorem exists_mask_entry (index : F ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (prev : ∀ x, x < β → Row x) (n : ℕ) :
    ∃ T : Set Vtx, #T ≤ ℵ_ (n : Ordinal) ∧
      (∀ S : MaskBucket index M β n, (T ∩ S.1.1.1.1.1 ∩ M β).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ backOf prev n x := by
  have hcard : #(MaskBucket index M β n) ≤ ℵ_ (n : Ordinal) :=
    (mk_le_of_injective Subtype.val_injective).trans (Erdos1168.Stick.mk_Bucket_le index β n)
  obtain ⟨T,hT,hmeet,hfree⟩ := exists_free_transversal
    (aleph0_le_aleph _) (backOf prev n) (mk_backOf_le prev n)
    hcard (fun S : MaskBucket index M β n => S.1.1.1.1.1 ∩ M β)
    (fun S => S.2)
  exact ⟨T,hT,fun S => by simpa only [inter_assoc] using hmeet S,hfree⟩

noncomputable def maskStep (index : F ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (prev : ∀ x, x < β → Row x) : Row β :=
  fun n => ⟨(exists_mask_entry index M β prev n).choose ∩ M β ∩ Iio β,
    (mk_le_mk_of_subset (inter_subset_left.trans inter_subset_left)).trans
      (exists_mask_entry index M β prev n).choose_spec.1,
    inter_subset_right⟩

noncomputable def maskRows (index : F ↪ Vtx) (M : Vtx → Set Vtx) : ∀ β, Row β :=
  wellFounded_lt.fix (maskStep index M)

noncomputable def MR (index : F ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (n : ℕ) : Set Vtx := (maskRows index M β n).1

theorem maskRows_eq (index : F ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) :
    maskRows index M β = maskStep index M β (fun x _ => maskRows index M x) :=
  WellFounded.fix_eq wellFounded_lt (maskStep index M) β

theorem MR_subset (index : F ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ) :
    MR index M β n ⊆ Iio β := (maskRows index M β n).2.2

theorem MR_mask (index : F ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ) :
    MR index M β n ⊆ M β := by
  unfold MR
  rw [maskRows_eq]
  exact fun _ h => h.1.2

theorem MR_meets (index : F ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ)
    (S : MaskBucket index M β n) :
    (MR index M β n ∩ S.1.1.1.1.1).Nonempty := by
  unfold MR
  rw [maskRows_eq]
  obtain ⟨x,hxT,hxM⟩ :=
    (exists_mask_entry index M β (fun x _ => maskRows index M x) n).choose_spec.2.1 S
  exact ⟨x,⟨⟨hxT.1,hxM⟩,S.1.1.2.2 hxT.2⟩,hxT.2⟩

theorem MR_free (index : F ↪ Vtx) (M : Vtx → Set Vtx) (β : Vtx) (n : ℕ)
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
theorem meets_full_mask (index : F ↪ Vtx) (M : Vtx → Set Vtx)
    (β : Vtx) (S : Erdos1168.Stick.Due index β)
    (h : ℵ_ ω ≤ #(↥(S.1.1.1 ∩ M β))) :
    ∃ n, (MR index M β n ∩ S.1.1.1).Nonempty := by
  obtain ⟨n,hn⟩ := exists_lt_cut (Erdos1168.Stick.slotOf index β S)
  exact ⟨n,MR_meets index M β n ⟨⟨S,hn⟩,(succ_aleph_nat_lt n).trans_le h⟩⟩

/-- Colour of the pair `x < y`. -/
noncomputable def maskEdge (index : F ↪ Vtx) (M : Vtx → Set Vtx) (x y : Vtx) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ MR index M y n then Nat.find h + 1 else 0

noncomputable def maskColouring (index : F ↪ Vtx) (M : Vtx → Set Vtx) : Sym2 Vtx → ℕ :=
  Sym2.lift ⟨fun x y => maskEdge index M (min x y) (max x y), fun x y => by
    simp only [min_comm x y, max_comm x y]⟩

theorem maskColouring_mk (index : F ↪ Vtx) (M : Vtx → Set Vtx) {x y : Vtx} (hxy : x < y) :
    maskColouring index M s(x, y) = maskEdge index M x y := by
  change maskEdge index M (min x y) (max x y) = _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]

theorem mem_MR_of_edge (index : F ↪ Vtx) (M : Vtx → Set Vtx) {x y : Vtx} {n : ℕ} (h : maskEdge index M x y = n + 1) :
    x ∈ MR index M y n := by
  classical
  unfold maskEdge at h
  split at h
  · rename_i hex
    have hn : Nat.find hex = n := by omega
    exact hn ▸ Nat.find_spec hex
  · omega

theorem maskEdge_pos (index : F ↪ Vtx) (M : Vtx → Set Vtx) {x y : Vtx} {n : ℕ} (h : x ∈ MR index M y n) :
    0 < maskEdge index M x y := by
  classical
  have hex : ∃ n, x ∈ MR index M y n := ⟨n, h⟩
  unfold maskEdge
  rw [dif_pos hex]
  omega

/-- No triangle `x < y < z` with all three edges of colour `n + 1`. -/
theorem mask_no_sorted_triangle (index : F ↪ Vtx) (M : Vtx → Set Vtx) {x y z : Vtx} {n : ℕ} (hxy : x < y)
    (hyz : y < z) (h₁ : maskColouring index M s(x, y) = n + 1)
    (h₂ : maskColouring index M s(x, z) = n + 1) (h₃ : maskColouring index M s(y, z) = n + 1) : False := by
  rw [maskColouring_mk index M hxy] at h₁
  rw [maskColouring_mk index M (hxy.trans hyz)] at h₂
  rw [maskColouring_mk index M hyz] at h₃
  exact MR_free index M z n (mem_MR_of_edge index M h₃) (mem_MR_of_edge index M h₂) hxy.ne'
    (mem_MR_of_edge index M h₁)

theorem mask_no_triangle (index : F ↪ Vtx) (M : Vtx → Set Vtx) (n : ℕ) (x y z : Vtx) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₁ : maskColouring index M s(x, y) = n + 1)
    (h₂ : maskColouring index M s(x, z) = n + 1) (h₃ : maskColouring index M s(y, z) = n + 1) : False := by
  have key : ∀ a b c : Vtx, a < b → b < c →
      ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 Vtx)) = {s(x, y), s(x, z), s(y, z)} →
      False := by
    intro a b c hab hbc hset
    have hall : ∀ e ∈ ({s(x, y), s(x, z), s(y, z)} : Set (Sym2 Vtx)),
        maskColouring index M e = n + 1 := by
      intro e he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [← hset] at hall
    exact mask_no_sorted_triangle index M hab hbc (hall _ (by simp)) (hall _ (by simp))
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

/-- A masked positive edge is an edge of the host. -/
theorem host_support (index : F ↪ Vtx) (host : Sym2 Vtx → ℕ)
    (x y : Vtx) (hne : x ≠ y)
    (h : maskColouring index (fun b => {a | host s(a,b) ≠ 0}) s(x,y) ≠ 0) :
    host s(x,y) ≠ 0 := by
  let M (b : Vtx) : Set Vtx := {a | host s(a,b) ≠ 0}
  change maskColouring index M s(x,y) ≠ 0 at h
  have aux (a b : Vtx) (hab : a < b) (hc : maskColouring index M s(a,b) ≠ 0) :
      host s(a,b) ≠ 0 := by
    rw [maskColouring_mk index M hab] at hc
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
    exact MR_mask index M b n (mem_MR_of_edge index M hn)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux x y hlt h
  · rw [Sym2.eq_swap] at h ⊢
    exact aux y x hgt h

/-- A full mask intersection with an indexed member of a catalogue
forces an edge, for any catalogue (not necessarily all requirements). -/
theorem positive_of_due_mask (index : F ↪ Vtx) (host : Sym2 Vtx → ℕ)
    (X : Set Vtx) (β : Vtx) (hβ : β ∈ X)
    (S : Erdos1168.Stick.Due index β) (hS : S.1.1.1 ⊆ X)
    (h : ℵ_ ω ≤ #(↥(S.1.1.1 ∩ {a | host s(a,β) ≠ 0}))) :
    ∃ x ∈ X, x ≠ β ∧ 0 < maskColouring index
      (fun b => {a | host s(a,b) ≠ 0}) s(x,β) := by
  let M (b : Vtx) : Set Vtx := {a | host s(a,b) ≠ 0}
  obtain ⟨n,x,hxR,hxS⟩ := meets_full_mask index M β S h
  have hxβ := MR_subset index M β n hxR
  exact ⟨x,hS hxS,hxβ.ne,by
    rw [maskColouring_mk index M hxβ]
    exact maskEdge_pos index M hxR⟩

/-- A zero set for the extracted graph has small host traces into
every due catalogue member that it contains. -/
theorem sparse_mask_of_zero (index : F ↪ Vtx) (host : Sym2 Vtx → ℕ)
    (X : Set Vtx) (hz : ZeroOn
      (maskColouring index (fun b => {a | host s(a,b) ≠ 0})) X)
    (β : Vtx) (hβ : β ∈ X) (S : Erdos1168.Stick.Due index β)
    (hS : S.1.1.1 ⊆ X) :
    #(↥(S.1.1.1 ∩ {a | host s(a,β) ≠ 0})) < ℵ_ ω := by
  by_contra! h
  obtain ⟨x,hx,hne,hpos⟩ := positive_of_due_mask index host X β hβ S hS h
  exact (Nat.ne_of_gt hpos) (hz x hx β hβ hne)

/-- A host-adapted indexed catalogue suffices for extraction. -/
theorem extract_of_mask_catalogue (index : F ↪ Vtx)
    (host : Sym2 Vtx → ℕ)
    (hcover : ∀ X : Set Vtx, #X = ℵ_ (ω + 1) →
      ∃ β ∈ X, ∃ S : Erdos1168.Stick.Due index β, S.1.1.1 ⊆ X ∧
        ℵ_ ω ≤ #(↥(S.1.1.1 ∩ {a | host s(a,β) ≠ 0}))) :
    ∃ c : Sym2 Vtx → ℕ,
      (∀ x y, x ≠ y → c s(x,y) ≠ 0 → host s(x,y) ≠ 0) ∧
      (∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn c A) ∧
      (∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
        c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) := by
  let M (b : Vtx) : Set Vtx := {a | host s(a,b) ≠ 0}
  refine ⟨maskColouring index M,host_support index host,?_,mask_no_triangle index M⟩
  intro X hX hz
  obtain ⟨β,hβ,S,hS,h⟩ := hcover X hX
  exact (sparse_mask_of_zero index host X hz β hβ S hS).not_ge h

end Catalogue

/-- The power equality is used only to enumerate the catalogue;
the large-neighbor pool supplies its coverage. -/
theorem extract_of_power_eq
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1))
    (host : Sym2 Vtx → ℕ)
    (hit : ∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn host A) :
    ∃ c : Sym2 Vtx → ℕ,
      (∀ x y, x ≠ y → c s(x,y) ≠ 0 → host s(x,y) ≠ 0) ∧
      (∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn c A) ∧
      (∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
        c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) := by
  classical
  let F : Set Req := Set.univ
  obtain ⟨index⟩ := (Cardinal.le_def F Vtx).mp
    (by simpa [F] using mk_Req_le_of_power_eq hpow)
  apply extract_of_mask_catalogue index host
  intro X hX
  have hered (S : Set Vtx) (_ : S ⊆ X) (h : ℵ_ ω < #S) :
      ¬ ZeroOn host S := by
    apply hit S
    apply le_antisymm
    · exact (mk_set_le S).trans mk_Vtx.le
    · rw [← succ_aleph_omega]
      exact Order.succ_le_of_lt h
  obtain ⟨D,hDX,hD,hpool⟩ := large_neighbor_pool host (aleph0_le_aleph ω) X hered
  have hout : ∃ y ∈ X, y ∉ D := by
    by_contra! h
    have hc := (mk_le_mk_of_subset h).trans hD
    rw [hX, ← succ_aleph_omega] at hc
    exact (Order.lt_succ _).not_ge hc
  obtain ⟨y,hy,hyD⟩ := hout
  have hDc : #D = ℵ_ ω :=
    le_antisymm hD ((hpool y hy hyD).trans
      (mk_le_mk_of_subset (show neighbors host D y ⊆ D from fun _ h => h.1)))
  let S : F := ⟨⟨D,hDc⟩,Set.mem_univ _⟩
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
  let t : Vtx := max a (index S)
  have hβ : ∃ β ∈ X, t < β := by
    by_contra! hn
    have hle : #X ≤ #(Iic t) := mk_le_mk_of_subset fun b hb => hn b hb
    have hlt : #(Iic t) < ℵ_ (ω + 1) := by
      have := mk_Iic_lt t (by rw [mk_Vtx, type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)
      rwa [mk_Vtx] at this
    rw [hX] at hle
    exact hlt.not_ge hle
  obtain ⟨β,hβX,htβ⟩ := hβ
  let Q : Erdos1168.Stick.Due index β := ⟨S,(le_max_right _ _).trans_lt htβ,
    fun s hs => ((ha s hs).trans_le (le_max_left _ _)).trans htβ⟩
  have hnot : β ∉ D := fun h => ((ha β h).trans_le (le_max_left _ _)).not_ge htβ.le
  exact ⟨β,hβX,Q,hDX,(hpool β hβX hnot).trans
    (mk_le_mk_of_subset
      (show neighbors host D β ⊆ Q.1.1.1 ∩ {a | host s(a,β) ≠ 0}
        from fun _ h => ⟨h.1,h.2.2⟩))⟩

end Erdos1168.HostExtraction

#print axioms Erdos1168.HostExtraction.large_neighbor_pool
#print axioms Erdos1168.HostExtraction.MR_free
#print axioms Erdos1168.HostExtraction.meets_full_mask

#print axioms Erdos1168.HostExtraction.extract_of_power_eq
#print axioms Erdos1168.HostExtraction.sparse_mask_of_zero
#print axioms Erdos1168.HostExtraction.extract_of_mask_catalogue
