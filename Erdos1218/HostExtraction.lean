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

/-- If each right endpoint has at most μ neighbors in the union of a
pairwise disjoint family of more than μ left blocks, it misses a
whole block. A regular-sized right set then gives a common block. -/
theorem rectangle_of_disjoint_blocks {V J : Type} (host : Sym2 V → ℕ)
    (L : J → Set V) (R : Set V) (μ : Cardinal.{0})
    (hdis : Pairwise (fun i j => Disjoint (L i) (L j)))
    (hJ : μ < #J) (hR : ℵ₀ ≤ #R) (hcof : #J < (#R).ord.cof)
    (hsmall : ∀ y ∈ R, #(↥{x | x ∈ ⋃ j, L j ∧ host s(x,y) ≠ 0}) ≤ μ) :
    ∃ (j : J) (B : Set V), B ⊆ R ∧ #B = #R ∧
      ∀ x ∈ L j, ∀ y ∈ B, host s(x,y) = 0 := by
  classical
  have miss (y : R) : ∃ j, ∀ x ∈ L j, host s(x,y.1) = 0 := by
    by_contra! hn
    choose x hx hp using hn
    let e (j : J) : {x | x ∈ ⋃ j, L j ∧ host s(x,y.1) ≠ 0} :=
      ⟨x j,mem_iUnion.mpr ⟨j,hx j⟩,hp j⟩
    have hi : Function.Injective e := by
      intro i j he
      by_contra hne
      have h : x i = x j := congrArg Subtype.val he
      exact Set.disjoint_left.mp (hdis hne) (hx i) (h.symm ▸ hx j)
    exact hJ.not_ge ((mk_le_of_injective hi).trans (hsmall y.1 y.2))
  choose g hg using miss
  obtain ⟨j,hj⟩ := infinite_pigeonhole g hR hcof
  let B : Set V := Subtype.val '' (g ⁻¹' {j})
  refine ⟨j,B,?_,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.2
  · rw [show #B = #(g ⁻¹' {j}) from mk_image_eq Subtype.val_injective]
    exact hj
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := hy
    have he : g z = j := hz
    exact hg z x (he.symm ▸ hx)

/-- At aleph omega, a λ-by-κ graph rectangle with all right traces
smaller than λ has a λ-by-κ all-zero subrectangle. No strong-limit
assumption is needed. -/
theorem zero_rectangle_of_small_traces {V : Type} (host : Sym2 V → ℕ)
    (S R : Set V) (hS : #S = ℵ_ ω) (hR : #R = ℵ_ (ω+1))
    (hsmall : ∀ y ∈ R, #(↥(S ∩ {x | host s(x,y) ≠ 0})) < ℵ_ ω) :
    ∃ L B : Set V, L ⊆ S ∧ B ⊆ R ∧ #L = ℵ_ ω ∧ #B = ℵ_ (ω+1) ∧
      ∀ x ∈ L, ∀ y ∈ B, host s(x,y) = 0 := by
  classical
  have hbound (y : R) : ∃ n : ℕ,
      #(↥(S ∩ {x | host s(x,y.1) ≠ 0})) ≤ ℵ_ (n : Ordinal) := by
    have h := hsmall y.1 y.2
    rw [aleph_limit isSuccLimit_omega0] at h
    obtain ⟨o,ho⟩ := exists_lt_of_lt_ciSup' h
    obtain ⟨n,hn⟩ := lt_omega0.mp o.2
    exact ⟨n,by rw [← hn]; exact ho.le⟩
  choose g hg using hbound
  have hreg := (isRegular_succ (aleph0_le_aleph ω : ℵ₀ ≤ ℵ_ ω)).cof_ord
  have hcof : (#R).ord.cof = ℵ_ (ω+1) := by
    rw [hR,← succ_aleph_omega,hreg]
  obtain ⟨n,hn⟩ := infinite_pigeonhole g (by rw [hR]; exact aleph0_le_aleph _)
    (by
      rw [mk_nat,hcof]
      exact (aleph0_le_aleph ω).trans_lt (aleph_lt_aleph.mpr (lt_add_one (ω : Ordinal))))
  let R' : Set V := Subtype.val '' (g ⁻¹' {n})
  have hRR : R' ⊆ R := by rintro _ ⟨y,_,rfl⟩; exact y.2
  have hR' : #R' = ℵ_ (ω+1) := by
    rw [show #R' = #(g ⁻¹' {n}) from mk_image_eq Subtype.val_injective,hn,hR]
  have hs (y : V) (hy : y ∈ R') :
      #(↥(S ∩ {x | host s(x,y) ≠ 0})) ≤ ℵ_ (n : Ordinal) := by
    obtain ⟨z,hz,rfl⟩ := hy
    have he : g z = n := hz
    simpa only [he] using hg z
  let J := (Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0})).ord.ToType
  let K := (ℵ_ ω : Cardinal.{0}).ord.ToType
  have hJ : #J = Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0}) := mk_ord_toType _
  have hK : #K = ℵ_ ω := mk_ord_toType _
  have hprod : #(J × K) ≤ #S := by
    rw [mk_prod,hJ,hK,hS]
    simp only [Cardinal.lift_id]
    exact ((mul_le_mul' (succ_aleph_nat_lt n).le le_rfl).trans
      (mul_eq_self (aleph0_le_aleph ω)).le)
  obtain ⟨e⟩ := (Cardinal.le_def (J × K) S).mp hprod
  let L (j : J) : Set V := range (fun k : K => (e (j,k)).1)
  have hL (j : J) : L j ⊆ S := by rintro _ ⟨k,rfl⟩; exact (e (j,k)).2
  have hsize (j : J) : #(L j) = ℵ_ ω := by
    have hinj : Function.Injective (fun k : K => (e (j,k)).1) := by
      intro a b he
      exact congrArg Prod.snd (e.injective (Subtype.ext he))
    rw [show #(L j) = #K from mk_range_eq _ hinj,hK]
  have hdis : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a,rfl⟩ ⟨b,hb⟩
    exact hij (congrArg Prod.fst (e.injective (Subtype.ext hb.symm)))
  have hsub : ⋃ j, L j ⊆ S := iUnion_subset hL
  obtain ⟨j,B,hB,hBcard,hzero⟩ := rectangle_of_disjoint_blocks host L R'
    (ℵ_ (n : Ordinal)) hdis
    (by rw [hJ]; exact Order.lt_succ _)
    (by rw [hR']; exact aleph0_le_aleph _)
    (by rw [hR',← succ_aleph_omega,hreg,hJ, succ_aleph_omega]
        exact (succ_aleph_nat_lt n).trans
          (aleph_lt_aleph.mpr (lt_add_one (ω : Ordinal))))
    (fun y hy => (mk_le_mk_of_subset (show {x | x ∈ ⋃ j, L j ∧ host s(x,y) ≠ 0} ⊆
      S ∩ {x | host s(x,y) ≠ 0} from fun _ hx => ⟨hsub hx.1,hx.2⟩)).trans (hs y hy))
  exact ⟨L j,B,hL j,hB.trans hRR,hsize j,hBcard.trans hR',hzero⟩

/-- Every full zero region of the masked stick construction yields a
full-sized nonedge rectangle on the host. -/
theorem zero_region_has_host_rectangle {F : Set Req}
    (index : F ↪ Vtx) (host : Sym2 Vtx → ℕ)
    (X : Set Vtx) (hX : #X = ℵ_ (ω+1))
    (hz : ZeroOn (maskColouring index (fun b => {a | host s(a,b) ≠ 0})) X)
    (S : F) (hSX : S.1.1 ⊆ X) :
    ∃ L R : Set Vtx, L ⊆ S.1.1 ∧ R ⊆ X ∧ #L = ℵ_ ω ∧ #R = ℵ_ (ω+1) ∧
      (∀ x ∈ L, ∀ y ∈ R, x < y) ∧
      ∀ x ∈ L, ∀ y ∈ R, host s(x,y) = 0 := by
  classical
  have hbdd : ∃ a : Vtx, ∀ x ∈ S.1.1, x < a := by
    by_contra! hn
    have hcof : IsCofinal S.1.1 := fun a => by
      obtain ⟨x,hx,hax⟩ := hn a
      exact ⟨x,hx,hax⟩
    have h := Order.cof_le hcof
    rw [Ordinal.cof_toType, ← succ_aleph_omega,
      (isRegular_succ (aleph0_le_aleph ω)).cof_ord, S.1.2] at h
    exact (Order.lt_succ _).not_ge h
  obtain ⟨a,ha⟩ := hbdd
  let t := max a (index S)
  let Y : Set Vtx := X ∩ Ioi t
  have hY : #Y = ℵ_ (ω+1) := by
    apply le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans hX.le)
    by_contra! h
    have hYle : #Y ≤ ℵ_ ω := by
      exact Order.lt_succ_iff.mp (h.trans_eq succ_aleph_omega.symm)
    have hinit : #(Iic t) ≤ ℵ_ ω := by
      apply Order.lt_succ_iff.mp
      rw [succ_aleph_omega]
      have h := mk_Iic_lt t (by rw [mk_Vtx,type_toType])
        (by rw [mk_Vtx]; exact aleph0_le_aleph _)
      rwa [mk_Vtx] at h
    have hcov : X ⊆ Y ∪ Iic t := by
      intro x hx
      by_cases ht : t < x
      · exact Or.inl ⟨hx,ht⟩
      · exact Or.inr (le_of_not_gt ht)
    have hbad := (mk_le_mk_of_subset hcov).trans
      ((mk_union_le _ _).trans ((add_le_add hYle hinit).trans
        (add_eq_self (aleph0_le_aleph ω)).le))
    rw [hX,← succ_aleph_omega] at hbad
    exact (Order.lt_succ _).not_ge hbad
  have small (y : Vtx) (hy : y ∈ Y) :
      #(↥(S.1.1 ∩ {x | host s(x,y) ≠ 0})) < ℵ_ ω := by
    let Q : Erdos1168.Stick.Due index y :=
      ⟨S,(le_max_right _ _).trans_lt hy.2,
        fun x hx => ((ha x hx).trans_le (le_max_left _ _)).trans hy.2⟩
    exact sparse_mask_of_zero index host X hz y hy.1 Q hSX
  obtain ⟨L,R,hL,hR,hLc,hRc,hz'⟩ :=
    zero_rectangle_of_small_traces host S.1.1 Y S.1.2 hY small
  exact ⟨L,R,hL,hR.trans inter_subset_left,hLc,hRc,
    fun x hx y hy => ((ha x (hL hx)).trans_le (le_max_left _ _)).trans (hR hy).2,hz'⟩

/-- Ordinary stick suffices for host extraction whenever the host has
no ordered λ-by-κ zero rectangle. This premise implies the no-large-
independent-set condition but need not give a full clique. -/
theorem extract_of_stick_no_zero_rectangle (hs : Erdos1168.Stick.Stick1168)
    (host : Sym2 Vtx → ℕ)
    (hrect : ∀ L R : Set Vtx, #L = ℵ_ ω → #R = ℵ_ (ω+1) →
      (∀ x ∈ L, ∀ y ∈ R, x < y) →
      (∀ x ∈ L, ∀ y ∈ R, host s(x,y) = 0) → False) :
    ∃ c : Sym2 Vtx → ℕ,
      (∀ x y, x ≠ y → c s(x,y) ≠ 0 → host s(x,y) ≠ 0) ∧
      (∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn c A) ∧
      (∀ n x y z, x ≠ y → x ≠ z → y ≠ z →
        c s(x,y) = n+1 → c s(x,z) = n+1 → c s(y,z) = n+1 → False) := by
  obtain ⟨F,hF,hcover⟩ := hs
  obtain ⟨index⟩ := (Cardinal.le_def F Vtx).mp hF
  let M (b : Vtx) : Set Vtx := {a | host s(a,b) ≠ 0}
  refine ⟨maskColouring index M,host_support index host,?_,mask_no_triangle index M⟩
  intro A hA hz
  obtain ⟨S,hS⟩ := hcover A hA
  obtain ⟨L,R,_,_,hL,hR,hsep,hzero⟩ := zero_region_has_host_rectangle index host A hA hz S hS
  exact hrect L R hL hR hsep hzero

end Erdos1168.HostExtraction

#print axioms Erdos1168.HostExtraction.large_neighbor_pool
#print axioms Erdos1168.HostExtraction.MR_free
#print axioms Erdos1168.HostExtraction.meets_full_mask

#print axioms Erdos1168.HostExtraction.extract_of_power_eq
#print axioms Erdos1168.HostExtraction.sparse_mask_of_zero
#print axioms Erdos1168.HostExtraction.extract_of_mask_catalogue

#print axioms Erdos1168.HostExtraction.rectangle_of_disjoint_blocks
#print axioms Erdos1168.HostExtraction.zero_rectangle_of_small_traces
#print axioms Erdos1168.HostExtraction.zero_region_has_host_rectangle
#print axioms Erdos1168.HostExtraction.extract_of_stick_no_zero_rectangle
