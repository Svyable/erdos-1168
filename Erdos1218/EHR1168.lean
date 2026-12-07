module

public import Erdos1218.FCDefs
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Erdős 1168 under GCH: `ℵ_{ω+1} ↛ (ℵ_{ω+1}, 3, 3, …)²_{ℵ₀}`

The theorem is due to Erdős, Hajnal and Rado [EHR65]. This is an independent Lean proof.
The proof idea (free transversals of small back-neighbourhoods, buckets indexed by `ℵ_n`,
and a recursion along `ω_{ω+1}` over an enumeration of the `ℵ_ω`-subsets supplied by GCH)
follows Ian Qvist's earlier Lean proof, lefttosolve2/open-math-agents PR #3357
(https://github.com/lefttosolve2/open-math-agents/pull/3357), which we credit as the source
of the argument. No code from that proof is copied; the free transversal lemma here is proved
by a different route (fresh points chosen along `μ⁺⁺` stages instead of closure layers).

Outline.
* `exists_free_transversal`: if every back set has size `≤ μ` and `μ⁺ < #(A i)` for at most
  `μ` sets `A i`, then some set of size `≤ μ` meets every `A i` and contains no `x, y` with
  `y ∈ back x`.
* Under GCH there are only `ℵ_{ω+1}` subsets of size `ℵ_ω`; enumerate them by vertices.
* At vertex `β` and colour `n + 1`, pick a free transversal of the requirements met before
  `β` lying below `β`, sorted into buckets of size `ℵ_n`. Give the pair `{x, β}` colour `n + 1`
  for the least such `n` with `x` in the transversal.

References:
* [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*,
  Acta Math. Acad. Sci. Hungar. 16 (1965), 93–196, https://doi.org/10.1007/BF01886396

AI-assisted development.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.EHR

universe u

theorem mk_Iio_toType_lt {c : Cardinal.{u}} (i : c.ord.ToType) : #(Iio i) < c := by
  have h := mk_Iio_lt i (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at h

theorem mk_iUnion_le_mul {α ι : Type u} {κ : Cardinal.{u}} (A : ι → Set α)
    (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ #ι * κ :=
  (mk_iUnion_le A).trans (mul_le_mul' le_rfl (ciSup_le' hA))

/-! ### Free transversals -/

section FreeTransversal

variable {V ι : Type u} {μ : Cardinal.{u}}

/-- Stages for the free transversal construction: `μ⁺⁺` of them. -/
abbrev Stage (μ : Cardinal.{u}) : Type u := (Order.succ (Order.succ μ)).ord.ToType

/-- Everything chosen before stage `a`, together with the back sets of those points. -/
def used (back : V → Set V) {a : Stage μ} (prev : ∀ b : Stage μ, b < a → ι → V) : Set V :=
  ⋃ b : Iio a, ⋃ i, insert (prev b.1 b.2 i) (back (prev b.1 b.2 i))

theorem mk_used_le (hμ : ℵ₀ ≤ μ) (back : V → Set V) (hback : ∀ x, #(back x) ≤ μ)
    (hι : #ι ≤ μ) {a : Stage μ} (prev : ∀ b : Stage μ, b < a → ι → V) :
    #(used back prev) ≤ Order.succ μ := by
  have hins (x : V) : #(insert x (back x) : Set V) ≤ μ :=
    mk_insert_le.trans ((add_le_add_left (hback x) 1).trans (add_one_of_aleph0_le hμ).le)
  have hinner (b : Iio a) : #(⋃ i, insert (prev b.1 b.2 i) (back (prev b.1 b.2 i))) ≤ μ :=
    (mk_iUnion_le_mul _ fun i => hins _).trans
      ((mul_le_mul' hι le_rfl).trans (mul_eq_self hμ).le)
  have hIio : #(Iio a) ≤ Order.succ μ :=
    Order.lt_succ_iff.mp (mk_Iio_toType_lt a)
  refine (mk_iUnion_le_mul _ hinner).trans ?_
  calc #(Iio a) * μ ≤ Order.succ μ * Order.succ μ := mul_le_mul' hIio (Order.le_succ μ)
    _ = Order.succ μ := mul_eq_self (hμ.trans (Order.le_succ μ))

theorem exists_fresh (hμ : ℵ₀ ≤ μ) (back : V → Set V) (hback : ∀ x, #(back x) ≤ μ)
    (hι : #ι ≤ μ) (A : ι → Set V) (hA : ∀ i, Order.succ μ < #(A i)) {a : Stage μ}
    (prev : ∀ b : Stage μ, b < a → ι → V) (i : ι) : ∃ x ∈ A i, x ∉ used back prev := by
  by_contra! h
  have hsub : A i ⊆ used back prev := h
  exact (not_le_of_gt (hA i))
    ((mk_le_mk_of_subset hsub).trans (mk_used_le hμ back hback hι prev))

theorem exists_free_transversal (hμ : ℵ₀ ≤ μ) (back : V → Set V)
    (hback : ∀ x, #(back x) ≤ μ) (hι : #ι ≤ μ) (A : ι → Set V)
    (hA : ∀ i, Order.succ μ < #(A i)) :
    ∃ T : Set V, #T ≤ μ ∧ (∀ i, (T ∩ A i).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ back x := by
  classical
  -- Fresh points at every stage.
  let F : ∀ a : Stage μ, (∀ b, b < a → ι → V) → ι → V := fun a prev i =>
    (exists_fresh hμ back hback hι A hA prev i).choose
  let P : Stage μ → ι → V := wellFounded_lt.fix F
  have hP (a : Stage μ) : P a = F a (fun b _ => P b) := WellFounded.fix_eq wellFounded_lt F a
  have hPA (a : Stage μ) (i : ι) : P a i ∈ A i := by
    rw [hP]; exact (exists_fresh hμ back hback hι A hA (a := a) _ i).choose_spec.1
  have hPfresh {a b : Stage μ} (hba : b < a) (i j : ι) :
      P a i ≠ P b j ∧ P a i ∉ back (P b j) := by
    have h := (exists_fresh hμ back hback hι A hA (a := a) (fun b _ => P b) i).choose_spec.2
    have hPai : P a i =
        (exists_fresh hμ back hback hι A hA (a := a) (fun b _ => P b) i).choose := by
      rw [hP]
    rw [← hPai] at h
    refine ⟨fun he => h ?_, fun hm => h ?_⟩
    · exact mem_iUnion.2 ⟨⟨b, hba⟩, mem_iUnion.2 ⟨j, he ▸ mem_insert _ _⟩⟩
    · exact mem_iUnion.2 ⟨⟨b, hba⟩, mem_iUnion.2 ⟨j, mem_insert_of_mem _ hm⟩⟩
  -- Stage `b < a` is adjacent to `a` when a point of `b` is a back neighbour at `a`.
  let adj (b a : Stage μ) : Prop := b < a ∧ ∃ j k, P b j ∈ back (P a k)
  have hadj_card (a : Stage μ) : #{b // adj b a} ≤ μ := by
    let w (b : {b // adj b a}) : ⋃ k, back (P a k) :=
      ⟨P b.1 b.2.2.choose, mem_iUnion.2 ⟨b.2.2.choose_spec.choose, b.2.2.choose_spec.choose_spec⟩⟩
    have hw : Function.Injective w := by
      intro b c hbc
      have he : P b.1 b.2.2.choose = P c.1 c.2.2.choose := congrArg Subtype.val hbc
      apply Subtype.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hPfresh hlt _ _).1 he.symm
      · exact (hPfresh hgt _ _).1 he
    refine (mk_le_of_injective hw).trans ?_
    refine (mk_iUnion_le_mul _ fun k => hback _).trans ?_
    exact (mul_le_mul' hι le_rfl).trans (mul_eq_self hμ).le
  -- Colour the stages with `μ⁺` colours, adjacent stages getting different colours.
  have hfree_colour (a : Stage μ) (prev : ∀ b, b < a → (Order.succ μ).ord.ToType) :
      ∃ q : (Order.succ μ).ord.ToType, ∀ b (h : b < a), adj b a → prev b h ≠ q := by
    by_contra! hall
    let g (b : {b // adj b a}) : (Order.succ μ).ord.ToType := prev b.1 b.2.1
    have hsurj : Function.Surjective g := by
      intro q
      obtain ⟨b, hb, hadj, he⟩ := hall q
      exact ⟨⟨b, hadj⟩, he⟩
    have h1 := mk_le_of_surjective hsurj
    rw [mk_ord_toType] at h1
    exact (Order.lt_succ_of_le (hadj_card a)).not_ge (h1.trans le_rfl) |>.elim
  let G : ∀ a : Stage μ, (∀ b, b < a → (Order.succ μ).ord.ToType) → (Order.succ μ).ord.ToType :=
    fun a prev => (hfree_colour a prev).choose
  let χ : Stage μ → (Order.succ μ).ord.ToType := wellFounded_lt.fix G
  have hχ (a : Stage μ) : χ a = G a (fun b _ => χ b) := WellFounded.fix_eq wellFounded_lt G a
  have hχadj {b a : Stage μ} (h : adj b a) : χ b ≠ χ a := by
    rw [hχ a]
    exact (hfree_colour a (fun b _ => χ b)).choose_spec b h.1 h
  -- A large colour class.
  have hcard : #((Order.succ μ).ord.ToType) < #(Stage μ) := by
    rw [mk_ord_toType, mk_ord_toType]
    exact Order.lt_succ_of_not_isMax (not_isMax _)
  have hinf : ℵ₀ ≤ #(Stage μ) := by
    rw [mk_ord_toType]
    exact hμ.trans ((Order.le_succ μ).trans (Order.le_succ _))
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card_lt χ hcard hinf
  rw [mk_ord_toType] at hq
  obtain ⟨e⟩ : Nonempty (ι ↪ χ ⁻¹' {q}) :=
    (Cardinal.le_def _ _).mp (hι.trans ((Order.le_succ μ).trans hq.le))
  let x (i : ι) : V := P (e i).1 i
  refine ⟨range x, mk_range_le.trans hι, fun i => ⟨x i, mem_range_self i, hPA _ i⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hmem
  have hij : (e i).1 ≠ (e j).1 := by
    intro h
    have : i = j := e.injective (Subtype.ext h)
    exact hne (this ▸ rfl)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hPfresh hlt j i).2 hmem
  · have hq1 : χ (e j).1 = q := (e j).2
    have hq2 : χ (e i).1 = q := (e i).2
    exact hχadj ⟨hgt, j, i, hmem⟩ (hq1.trans hq2.symm)

end FreeTransversal

/-! ### The colouring at `ℵ_{ω+1}` -/

section Construction

/-- The vertices: the initial ordinal of `ℵ_{ω+1}`. -/
abbrev Vtx : Type := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType

/-- Requirements: the subsets of size `ℵ_ω`. -/
abbrev Req : Type := {S : Set Vtx // #S = ℵ_ ω}

theorem mk_Vtx : #Vtx = ℵ_ (ω + 1) := mk_ord_toType _

theorem succ_aleph_omega : Order.succ (ℵ_ ω : Cardinal.{0}) = ℵ_ (ω + 1) := succ_aleph ω

/-- Under GCH there are at most `ℵ_{ω+1}` requirements. -/
theorem mk_Req_le (hGCH : Cardinal.GCH) : #Req ≤ #Vtx := by
  have hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1) := by
    rw [hGCH ω, Order.succ_eq_add_one]
  have h1 : #Req ≤ #{t : Set Vtx // #t ≤ ℵ_ ω} := mk_subtype_mono fun t ht => ht.le
  refine h1.trans ((mk_bounded_set_le Vtx _).trans ?_)
  have hinf : ℵ₀ ≤ #Vtx := by rw [mk_Vtx]; exact aleph0_le_aleph _
  rw [max_eq_left hinf, mk_Vtx, ← hpow, ← power_mul, mul_eq_self (aleph0_le_aleph _)]

/-- Requirements already listed before `β` and lying below `β`. -/
abbrev Due (index : Req ↪ Vtx) (β : Vtx) : Type :=
  {S : Req // index S < β ∧ S.1 ⊆ Iio β}

theorem mk_Due_le (index : Req ↪ Vtx) (β : Vtx) : #(Due index β) ≤ ℵ_ ω := by
  have hinj : #(Due index β) ≤ #(Iio β) :=
    mk_le_of_injective (f := fun S : Due index β => (⟨index S.1, S.2.1⟩ : Iio β))
      fun S T h => Subtype.ext (index.injective (congrArg Subtype.val h))
  refine hinj.trans (Order.lt_succ_iff.mp ?_)
  rw [succ_aleph_omega]
  exact mk_Iio_toType_lt β

/-- The index type for buckets: the initial ordinal of `ℵ_ω`. -/
abbrev Slot : Type := (ℵ_ ω : Cardinal.{0}).ord.ToType

theorem ord_aleph_nat_lt (n : ℕ) :
    (ℵ_ (n : Ordinal) : Cardinal.{0}).ord < typeLT Slot := by
  rw [type_toType, ord_lt_ord, aleph_lt_aleph]
  exact natCast_lt_omega0 n

/-- The slot at position `ω_n`. -/
noncomputable def cut (n : ℕ) : Slot :=
  enum (α := Slot) (· < ·) ⟨_, ord_aleph_nat_lt n⟩

theorem mk_Iio_cut (n : ℕ) : #(Iio (cut n)) = ℵ_ (n : Ordinal) := by
  have h := card_typein (r := (· < · : Slot → Slot → Prop)) (cut n)
  rw [cut, typein_enum, card_ord] at h
  exact h.symm

theorem exists_lt_cut (w : Slot) : ∃ n : ℕ, w < cut n := by
  have hw : (typein (α := Slot) (· < ·) w).card < ℵ_ ω := by
    have := card_typein_lt (r := (· < · : Slot → Slot → Prop)) w (by rw [mk_ord_toType, type_toType])
    rwa [mk_ord_toType] at this
  generalize hc : (typein (α := Slot) (· < ·) w).card = c at hw
  rw [aleph_limit isSuccLimit_omega0] at hw
  obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup' hw
  obtain ⟨n, hn⟩ := lt_omega0.mp o.2
  refine ⟨n, ?_⟩
  rw [← typein_lt_typein (α := Slot) (· < ·), cut, typein_enum, lt_ord, hc]
  rwa [← hn]

/-- Buckets of due requirements, each of size at most `ℵ_n`. -/
noncomputable def slotOf (index : Req ↪ Vtx) (β : Vtx) : Due index β ↪ Slot :=
  ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact mk_Due_le index β)).some

abbrev Bucket (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) : Type :=
  {S : Due index β // slotOf index β S < cut n}

theorem mk_Bucket_le (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) :
    #(Bucket index β n) ≤ ℵ_ (n : Ordinal) := by
  rw [← mk_Iio_cut n]
  exact mk_le_of_injective (f := fun S : Bucket index β n => (⟨slotOf index β S.1, S.2⟩ : Iio (cut n)))
    fun S T h => Subtype.ext ((slotOf index β).injective (congrArg Subtype.val h))

theorem succ_aleph_nat_lt (n : ℕ) :
    Order.succ (ℵ_ (n : Ordinal) : Cardinal.{0}) < ℵ_ ω := by
  rw [succ_aleph, aleph_lt_aleph, ← Nat.cast_add_one]
  exact natCast_lt_omega0 _

/-- A row of choices at vertex `β`: for each `n`, a set below `β` of size at most `ℵ_n`. -/
abbrev Row (β : Vtx) : Type := (n : ℕ) → {T : Set Vtx // #T ≤ ℵ_ (n : Ordinal) ∧ T ⊆ Iio β}

/-- The back sets at colour `n` induced by earlier rows. -/
noncomputable def backOf {β : Vtx} (prev : ∀ x, x < β → Row x) (n : ℕ) (x : Vtx) : Set Vtx :=
  if h : x < β then (prev x h n).1 else ∅

theorem mk_backOf_le {β : Vtx} (prev : ∀ x, x < β → Row x) (n : ℕ) (x : Vtx) :
    #(backOf prev n x) ≤ ℵ_ (n : Ordinal) := by
  unfold backOf
  split
  · exact (prev x _ n).2.1
  · simp

theorem exists_row_entry (index : Req ↪ Vtx) (β : Vtx) (prev : ∀ x, x < β → Row x) (n : ℕ) :
    ∃ T : Set Vtx, #T ≤ ℵ_ (n : Ordinal) ∧
      (∀ S : Bucket index β n, (T ∩ S.1.1.1).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ backOf prev n x :=
  exists_free_transversal (aleph0_le_aleph _) (backOf prev n) (mk_backOf_le prev n)
    (mk_Bucket_le index β n) (fun S : Bucket index β n => S.1.1.1)
    (fun S => by rw [S.1.1.2]; exact succ_aleph_nat_lt n)

noncomputable def rowStep (index : Req ↪ Vtx) (β : Vtx) (prev : ∀ x, x < β → Row x) : Row β :=
  fun n => ⟨(exists_row_entry index β prev n).choose ∩ Iio β,
    (mk_le_mk_of_subset inter_subset_left).trans (exists_row_entry index β prev n).choose_spec.1,
    inter_subset_right⟩

noncomputable def rows (index : Req ↪ Vtx) : ∀ β : Vtx, Row β :=
  wellFounded_lt.fix (rowStep index)

/-- `R index β n`: the points joined to `β` with colour `n + 1` (unless a smaller colour
applies). -/
noncomputable def R (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) : Set Vtx := (rows index β n).1

theorem rows_eq (index : Req ↪ Vtx) (β : Vtx) :
    rows index β = rowStep index β (fun x _ => rows index x) :=
  WellFounded.fix_eq wellFounded_lt (rowStep index) β

theorem R_subset (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) : R index β n ⊆ Iio β :=
  (rows index β n).2.2

theorem R_meets (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) (S : Bucket index β n) :
    (R index β n ∩ S.1.1.1).Nonempty := by
  unfold R
  rw [rows_eq]
  obtain ⟨x, hxT, hxS⟩ :=
    (exists_row_entry index β (fun x _ => rows index x) n).choose_spec.2.1 S
  exact ⟨x, ⟨hxT, S.1.2.2 hxS⟩, hxS⟩

theorem R_free (index : Req ↪ Vtx) (β : Vtx) (n : ℕ) {x y : Vtx} (hx : x ∈ R index β n)
    (hy : y ∈ R index β n) (hxy : x ≠ y) : y ∉ R index x n := by
  have hxβ : x < β := R_subset index β n hx
  unfold R at hx hy ⊢
  rw [rows_eq] at hx hy
  have h := (exists_row_entry index β (fun x _ => rows index x) n).choose_spec.2.2
    x hx.1 y hy.1 hxy
  rwa [backOf, dif_pos hxβ] at h

/-! ### The colouring -/

/-- Colour of the pair `x < y`. -/
noncomputable def edge (index : Req ↪ Vtx) (x y : Vtx) : ℕ := by
  classical
  exact if h : ∃ n, x ∈ R index y n then Nat.find h + 1 else 0

noncomputable def colouring (index : Req ↪ Vtx) : Sym2 Vtx → ℕ :=
  Sym2.lift ⟨fun x y => edge index (min x y) (max x y), fun x y => by
    simp only [min_comm x y, max_comm x y]⟩

theorem colouring_mk (index : Req ↪ Vtx) {x y : Vtx} (hxy : x < y) :
    colouring index s(x, y) = edge index x y := by
  change edge index (min x y) (max x y) = _
  rw [min_eq_left hxy.le, max_eq_right hxy.le]

theorem mem_R_of_edge (index : Req ↪ Vtx) {x y : Vtx} {n : ℕ} (h : edge index x y = n + 1) :
    x ∈ R index y n := by
  classical
  unfold edge at h
  split at h
  · rename_i hex
    have hn : Nat.find hex = n := by omega
    exact hn ▸ Nat.find_spec hex
  · omega

theorem edge_pos (index : Req ↪ Vtx) {x y : Vtx} {n : ℕ} (h : x ∈ R index y n) :
    0 < edge index x y := by
  classical
  have hex : ∃ n, x ∈ R index y n := ⟨n, h⟩
  unfold edge
  rw [dif_pos hex]
  omega

/-- No triangle `x < y < z` with all three edges of colour `n + 1`. -/
theorem no_sorted_triangle (index : Req ↪ Vtx) {x y z : Vtx} {n : ℕ} (hxy : x < y)
    (hyz : y < z) (h₁ : colouring index s(x, y) = n + 1)
    (h₂ : colouring index s(x, z) = n + 1) (h₃ : colouring index s(y, z) = n + 1) : False := by
  rw [colouring_mk index hxy] at h₁
  rw [colouring_mk index (hxy.trans hyz)] at h₂
  rw [colouring_mk index hyz] at h₃
  exact R_free index z n (mem_R_of_edge index h₃) (mem_R_of_edge index h₂) hxy.ne'
    (mem_R_of_edge index h₁)

theorem no_triangle (index : Req ↪ Vtx) (n : ℕ) (x y z : Vtx) (hxy : x ≠ y) (hxz : x ≠ z)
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
theorem exists_positive (index : Req ↪ Vtx) (X : Set Vtx) (hX : #X = ℵ_ (ω + 1)) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ 0 < colouring index s(x, y) := by
  -- an `ℵ_ω`-subset of `X`
  obtain ⟨S, hSX, hS⟩ := le_mk_iff_exists_subset.mp
    (hX ▸ (aleph_lt_aleph.mpr (lt_add_one (ω : Ordinal.{0}))).le)
  let Sr : Req := ⟨S, hS⟩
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

/-- **Erdős–Hajnal–Rado under GCH** (Erdős 1168, GCH variant):
`ℵ_{ω+1} ↛ (ℵ_{ω+1}, 3, 3, …)²_{ℵ₀}`. -/
theorem not_cardinalCountableColorRamsey_of_GCH (hGCH : Cardinal.GCH) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨index⟩ := (Cardinal.le_def Req Vtx).mp (mk_Req_le hGCH)
  intro h
  obtain ⟨X, hX, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h (colouring index)
  · obtain ⟨x, hx, y, hy, hne, hpos⟩ := exists_positive index X hcard
    exact (Nat.ne_of_gt hpos) (hX x hx y hy hne)
  · exact no_triangle index n x y z hxy hxz hyz h₁ h₂ h₃

end Erdos1218.EHR

#print axioms Erdos1218.EHR.exists_free_transversal
#print axioms Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH
