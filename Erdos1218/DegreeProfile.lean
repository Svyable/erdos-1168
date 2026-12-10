module

public import Erdos1218.EHR1168
public import Erdos1218.ScheduledStick

/-!
# Degree profile of a witness colouring for Erdős 1168

This is the Lean formalization of `research/WEAKER-HYPOTHESES.md` §3 (the
"necessary obstruction"). Let `κ = ℵ_{ω+1}`, `λ = ℵ_ω`, and let `c` be a
*witness* colouring: no `κ`-sized set is `0`-homogeneous for `c`, and no
positive colour has a monochromatic triangle. For any `A` of size `κ`:

* for each `n`, the set of `β ∈ A` whose earlier positive degree in `A` is
  `< ℵ_n` has size `< κ` (`small_degree_lt`);
* hence the set of `β ∈ A` whose earlier positive degree is `< λ` has size
  `≤ λ` (`small_degree_lt_aleph_omega`);
* hence all but `≤ λ` vertices of `A` have earlier positive degree exactly
  `λ` (`degree_profile`).

The last step uses the point the ledger states without proof, which is in
fact the key elementary observation: the earlier neighbours of `β` lie in
`Iio β`, and `#(Iio β) < κ = λ⁺`, so `#(Iio β) ≤ λ` automatically
(`mk_PosNbrs_le`). Without it the "exactly `λ`" conclusion would not follow
from the small-degree bound alone.

The engine is a transfinite greedy colouring (`exists_proper_colouring`):
a graph whose every vertex has `< μ` earlier neighbours is `μ⁺`-colourable,
proved by well-founded recursion along the vertex order in the same style
as `exists_free_transversal` in `EHR1168.lean`.
No infinite-cardinal greedy colouring lemma of this form was found in
Mathlib (`Mathlib/Combinatorics/SimpleGraph/Coloring/` covers finite
colourings), so it is proved here. Combined with regularity of `κ`
(`card_iUnion_lt_iff_forall_of_isRegular`), a greedy colouring of the
small-degree vertices yields a `κ`-sized `0`-homogeneous set, contradicting
the witness hypothesis.

The same engine gives the schedule corollary (`no_bounded_schedule`): no
covering schedule in the sense of `ScheduledStick.Covers` can have all its
requirements bounded by one fixed `ℵ_m` (hence by any fixed `μ < λ`).
The argument does not go through the scheduled colouring's rows (whose
transversals for empty buckets are not controlled by the abstract
`exists_free_transversal` statement); instead it greeds the graph whose
edges join `β` to the members of its due requirements, and a large colour
class contradicts covering.

Nothing here touches the pending Palomar submit package: `Challenge.lean`,
`formalization.yaml` and `comparator.json` are unchanged.
-/

@[expose] public section

open Cardinal Ordinal Set
open Erdos1218.EHR

namespace Erdos1168.DegreeProfile

universe u

/-! ### Greedy colouring with `μ⁺` colours -/

section Greedy

variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {μ : Cardinal.{u}}

/-- **Greedy colouring.** If every vertex has fewer than `μ` earlier
neighbours, the graph is colourable with `μ⁺` colours, properly on every
earlier-neighbour pair. Proved by transfinite recursion along the vertex
order: at each vertex at most `μ` colours are forbidden, and `μ < μ⁺`.
(No infinitude hypothesis on `μ` is needed.) -/
theorem exists_proper_colouring (back : V → Set V)
    (hback : ∀ y, #(back y) < μ) (hlt : ∀ {y x}, x ∈ back y → x < y) :
    ∃ χ : V → (Order.succ μ).ord.ToType, ∀ {y x}, x ∈ back y → χ x ≠ χ y := by
  classical
  have step : ∀ (a : V) (prev : ∀ b, b < a → (Order.succ μ).ord.ToType),
      ∃ q, ∀ b (h : b < a), b ∈ back a → prev b h ≠ q := by
    intro a prev
    let f : back a → (Order.succ μ).ord.ToType := fun b => prev b.1 (hlt b.2)
    obtain ⟨q, hq⟩ : ∃ q, q ∉ range f := by
      by_contra hcon
      have hall : ∀ q, q ∈ range f := by
        intro q
        by_contra hq
        exact hcon ⟨q, hq⟩
      have huniv : range f = (univ : Set (Order.succ μ).ord.ToType) :=
        Set.eq_univ_of_forall hall
      have hlt : #(range f) < Order.succ μ :=
        (mk_range_le.trans_lt (hback a)).trans_le (Order.le_succ μ)
      rw [huniv, mk_univ, mk_ord_toType] at hlt
      exact (lt_irrefl _) hlt
    exact ⟨q, fun b h hb hEq => hq ⟨⟨b, hb⟩, hEq⟩⟩
  let G : ∀ a : V, (∀ b, b < a → (Order.succ μ).ord.ToType) → (Order.succ μ).ord.ToType :=
    fun a prev => (step a prev).choose
  let χ : V → (Order.succ μ).ord.ToType := wellFounded_lt.fix G
  have hχ (a : V) : χ a = G a (fun b _ => χ b) := WellFounded.fix_eq wellFounded_lt G a
  refine ⟨χ, fun {y x} hx => ?_⟩
  rw [hχ y]
  exact (step y (fun b _ => χ b)).choose_spec x (hlt hx) hx

/-- **Regular pigeonhole, set form.** If `κ` is regular, `S` has size `κ`,
and `S` is covered by fewer than `κ` sets, one of the covering sets has
size `κ`. -/
theorem exists_large_piece {V : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Set V} (hS : #S = κ) {ι : Type u} (hι : #ι < κ)
    (s : ι → Set V) (hcover : S ⊆ ⋃ i, s i) (hsub : ∀ i, s i ⊆ S) :
    ∃ i, #(s i) = κ := by
  by_contra! hall
  have hlt : ∀ i, #(s i) < κ := by
    intro i
    have hle : #(s i) ≤ κ := by
      have h := mk_le_mk_of_subset (hsub i)
      rwa [hS] at h
    exact lt_of_le_of_ne hle (hall i)
  have h := (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hι).mpr hlt
  have hle2 : #S ≤ #(⋃ i, s i) := mk_le_mk_of_subset hcover
  rw [hS] at hle2
  exact (lt_irrefl κ) (lt_of_le_of_lt hle2 h)

end Greedy

/-! ### The degree profile -/

/-- `κ = ℵ_{ω+1}` is regular, as a successor cardinal. -/
theorem kappa_regular : (ℵ_ (ω + 1) : Cardinal.{0}).IsRegular := by
  rw [← succ_aleph_omega]
  exact isRegular_succ (aleph0_le_aleph ω)

/-- A cardinal below `ℵ_ω` is below some `ℵ_n`. -/
theorem exists_aleph_nat_of_lt_aleph_omega {d : Cardinal.{0}} (hd : d < ℵ_ ω) :
    ∃ n : ℕ, d < ℵ_ (n : Ordinal) := by
  rw [aleph_limit isSuccLimit_omega0] at hd
  obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup' hd
  obtain ⟨n, hn⟩ := lt_omega0.mp o.2
  exact ⟨n, hn ▸ ho⟩

/-- Positive earlier neighbours of `β` inside `A` for the colouring `c`. -/
def PosNbrs (c : Sym2 Vtx → ℕ) (A : Set Vtx) (β : Vtx) : Set Vtx :=
  {α | α ∈ A ∧ α < β ∧ 0 < c s(α, β)}

/-- A *witness* colouring for Erdős 1168: no `κ`-sized `0`-homogeneous set
and no positive monochromatic triangle. This is the negation of
`CardinalCountableColorRamsey κ` for the single colouring `c`. -/
def IsWitness (c : Sym2 Vtx → ℕ) : Prop :=
  (∀ A : Set Vtx,
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x, y) = 0) → #A ≠ ℵ_ (ω + 1)) ∧
  ∀ (n : ℕ) (x y z : Vtx), x ≠ y → x ≠ z → y ≠ z →
    c s(x, y) = n + 1 → c s(x, z) = n + 1 → c s(y, z) = n + 1 → False

/-- When the Ramsey statement fails, some colouring is a witness. (The
failure of a universal statement only gives *some* failing colouring, not
that every colouring is a witness.) -/
theorem exists_witness_of_not_ramsey
    (h : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ c : Sym2 Vtx → ℕ, IsWitness c := by
  classical
  by_contra hcon
  have hcon : ∀ c, ¬ IsWitness c := by
    intro c hc
    exact hcon ⟨c, hc⟩
  apply h
  intro c
  by_cases hP : ∀ A : Set Vtx,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x, y) = 0) → #A ≠ ℵ_ (ω + 1)
  · right
    by_contra htri
    exact hcon c ⟨hP, fun n x y z hxy hxz hyz h₁ h₂ h₃ =>
      htri ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩⟩
  · obtain ⟨A, hA⟩ := not_forall.mp hP
    obtain ⟨hA1, hA2⟩ := not_imp.mp hA
    exact Or.inl ⟨A, hA1, not_not.mp hA2⟩

/-- A cardinal below `ℵ_{ω+1}` is at most `ℵ_ω`. -/
theorem card_le_aleph_omega_of_lt_aleph_succ {d : Cardinal.{0}}
    (hd : d < ℵ_ (ω + 1)) : d ≤ ℵ_ ω := by
  rw [← succ_aleph_omega] at hd
  exact Order.lt_succ_iff.mp hd

/-- Earlier positive degree is at most `λ` automatically: earlier neighbours
lie in `Iio β`, and `#(Iio β) < κ = λ⁺`. -/
theorem mk_PosNbrs_le (c : Sym2 Vtx → ℕ) (A : Set Vtx) (β : Vtx) :
    #(PosNbrs c A β) ≤ ℵ_ ω := by
  have hsub : PosNbrs c A β ⊆ Iio β := fun α hα => hα.2.1
  refine (mk_le_mk_of_subset hsub).trans ?_
  exact card_le_aleph_omega_of_lt_aleph_succ (mk_Iio_toType_lt β)

/-- Back sets for the greedy colouring in `small_degree_lt`: the earlier
positive neighbours that also lie in the small-degree set `S`, and only
there (the `β ∈ S` conjunct makes the back set empty outside `S`, so the
`< ℵ_n` bound is uniform). -/
def smallBack (c : Sym2 Vtx → ℕ) (A S : Set Vtx) (β : Vtx) : Set Vtx :=
  {α | α ∈ S ∧ α ∈ PosNbrs c A β ∧ β ∈ S}

theorem mem_smallBack {c : Sym2 Vtx → ℕ} {A S : Set Vtx} {β α : Vtx} :
    α ∈ smallBack c A S β ↔ β ∈ S ∧ α ∈ S ∧ α ∈ PosNbrs c A β := by
  constructor
  · intro h
    have h' : α ∈ S ∧ α ∈ PosNbrs c A β ∧ β ∈ S := h
    exact ⟨h'.2.2, h'.1, h'.2.1⟩
  · intro h
    show α ∈ S ∧ α ∈ PosNbrs c A β ∧ β ∈ S
    exact ⟨h.2.1, h.2.2, h.1⟩

theorem mk_smallBack_le {c : Sym2 Vtx → ℕ} {A S : Set Vtx} {β : Vtx} :
    #(smallBack c A S β) ≤ #(PosNbrs c A β) :=
  mk_le_mk_of_subset fun _α hα => (mem_smallBack.mp hα).2.2

theorem smallBack_eq_empty {c : Sym2 Vtx → ℕ} {A S : Set Vtx} {β : Vtx}
    (hβ : β ∉ S) : smallBack c A S β = ∅ := by
  ext α
  simp [mem_smallBack, hβ]

/-- For a witness `c` and `A` of size `κ`, fewer than `κ` vertices of `A`
have earlier positive degree `< ℵ_n`. Otherwise the induced graph on those
vertices has earlier degree `< ℵ_n`, so the greedy lemma colours it with
`ℵ_{n+1}` colours; regularity of `κ` gives a `κ`-sized colour class, which
is `0`-homogeneous, contradicting the witness hypothesis. -/
theorem small_degree_lt {c : Sym2 Vtx → ℕ} (hwit : IsWitness c)
    {A : Set Vtx} (hA : #A = ℵ_ (ω + 1)) (n : ℕ) :
    #{β ∈ A | #(PosNbrs c A β) < ℵ_ (n : Ordinal)} < ℵ_ (ω + 1) := by
  classical
  set S : Set Vtx := {β ∈ A | #(PosNbrs c A β) < ℵ_ (n : Ordinal)} with hSdef
  have hSA : S ⊆ A := fun β hβ => hβ.1
  have hSκ : #S ≤ ℵ_ (ω + 1) := hA ▸ mk_le_mk_of_subset hSA
  rcases lt_or_eq_of_le hSκ with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨χ, hχ⟩ := exists_proper_colouring
      (smallBack c A S)
      (fun β => by
        by_cases hβ : β ∈ S
        · exact (mk_smallBack_le (c := c) (A := A) (S := S) (β := β)).trans_lt hβ.2
        · rw [smallBack_eq_empty hβ, Cardinal.mk_eq_zero _]
          exact aleph_pos _)
      (fun {β α} hα => (mem_smallBack.mp hα).2.2.2.1)
    have hι : #((Order.succ (ℵ_ (n : Ordinal))).ord.ToType) < ℵ_ (ω + 1) := by
      rw [mk_ord_toType, succ_aleph]
      exact aleph_lt_aleph.mpr (by
        simp only [← Order.succ_eq_add_one]
        exact Order.succ_lt_succ (natCast_lt_omega0 n))
    obtain ⟨q, hq⟩ := exists_large_piece kappa_regular heq hι
      (fun q : (Order.succ (ℵ_ (n : Ordinal))).ord.ToType => S ∩ χ ⁻¹' {q})
      (fun β hβ => mem_iUnion.mpr ⟨χ β, ⟨hβ, by simp⟩⟩)
      (fun q => inter_subset_left)
    have hzero : ∀ x ∈ S ∩ χ ⁻¹' {q}, ∀ y ∈ S ∩ χ ⁻¹' {q}, x ≠ y →
        c s(x, y) = 0 := by
      intro x hx y hy hne
      by_contra hc0
      have hpos : 0 < c s(x, y) := Nat.pos_of_ne_zero hc0
      have hxq : χ x = q := Set.mem_singleton_iff.mp hx.2
      have hyq : χ y = q := Set.mem_singleton_iff.mp hy.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxb : x ∈ smallBack c A S y :=
          mem_smallBack.mpr ⟨hy.1, hx.1, hSA hx.1, hlt, hpos⟩
        exact hχ hxb (by rw [hxq, hyq])
      · have hpos' : 0 < c s(y, x) := by rwa [Sym2.eq_swap]
        have hyb : y ∈ smallBack c A S x :=
          mem_smallBack.mpr ⟨hx.1, hy.1, hSA hy.1, hgt, hpos'⟩
        exact hχ hyb (by rw [hyq, hxq])
    exact (hwit.1 _ hzero) hq

/-- The set of vertices of `A` with earlier positive degree `< λ` has size
`≤ λ`: it is the countable union of the `< ℵ_n` sets, each of size `≤ λ`. -/
theorem small_degree_lt_aleph_omega {c : Sym2 Vtx → ℕ} (hwit : IsWitness c)
    {A : Set Vtx} (hA : #A = ℵ_ (ω + 1)) :
    #{β ∈ A | #(PosNbrs c A β) < ℵ_ ω} ≤ ℵ_ ω := by
  have hset : {β ∈ A | #(PosNbrs c A β) < ℵ_ ω} =
      ⋃ n : ℕ, {β ∈ A | #(PosNbrs c A β) < ℵ_ (n : Ordinal)} := by
    ext β
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · intro ⟨hβA, hβ⟩
      obtain ⟨n, hn⟩ := exists_aleph_nat_of_lt_aleph_omega hβ
      exact ⟨n, hβA, hn⟩
    · rintro ⟨n, hβA, hβ⟩
      refine ⟨hβA, hβ.trans ?_⟩
      exact aleph_lt_aleph.mpr (natCast_lt_omega0 n)
  rw [hset]
  have hpiece : ∀ n : ℕ,
      #{β ∈ A | #(PosNbrs c A β) < ℵ_ (n : Ordinal)} ≤ ℵ_ ω := by
    intro n
    have h := small_degree_lt hwit hA n
    rw [← succ_aleph_omega] at h
    exact Order.lt_succ_iff.mp h
  calc #(⋃ n : ℕ, {β ∈ A | #(PosNbrs c A β) < ℵ_ (n : Ordinal)})
      ≤ #ℕ * ℵ_ ω := mk_iUnion_le_mul _ hpiece
    _ = ℵ_ ω := by
      rw [mk_nat]
      exact (mul_eq_max le_rfl (aleph0_le_aleph ω)).trans
        (max_eq_right (aleph0_le_aleph ω))

/-- **Degree profile.** For a witness `c` and `A` of size `κ`, all but
`≤ λ` vertices of `A` have earlier positive degree exactly `λ`. -/
theorem degree_profile {c : Sym2 Vtx → ℕ} (hwit : IsWitness c)
    {A : Set Vtx} (hA : #A = ℵ_ (ω + 1)) :
    #{β ∈ A | #(PosNbrs c A β) ≠ ℵ_ ω} ≤ ℵ_ ω := by
  refine (mk_le_mk_of_subset ?_).trans (small_degree_lt_aleph_omega hwit hA)
  intro β hβ
  exact ⟨hβ.1, lt_of_le_of_ne (mk_PosNbrs_le c A β) hβ.2⟩

/-! ### No uniformly bounded covering schedule -/

/-- Back sets for the schedule argument: the members, below `β`, of the
requirements due at `β`. -/
def scheduleBack (G : Erdos1168.ScheduledStick.Schedule) (β : Vtx) : Set Vtx :=
  {α | α < β ∧ ∃ n : ℕ, ∃ S : G.family β n, α ∈ S.1}

/-- If every requirement of `G` has size `≤ ℵ_m`, every requirement due at
`β` has index `n < m`: its size exceeds `ℵ_{n+1}`. -/
theorem lt_of_mem_family (G : Erdos1168.ScheduledStick.Schedule)
    {m : ℕ} (hbound : ∀ β n (S : G.family β n), #S.1 ≤ ℵ_ (m : Ordinal))
    {β : Vtx} {n : ℕ} (S : G.family β n) : n < m := by
  have h1 : Order.succ (ℵ_ (n : Ordinal)) < ℵ_ (m : Ordinal) :=
    (G.large β n S).trans_le (hbound β n S)
  have h2 : ℵ_ (n : Ordinal) < ℵ_ (m : Ordinal) :=
    lt_of_le_of_lt (Order.le_succ _) h1
  by_contra hnm
  have hnm : m ≤ n := not_lt.mp hnm
  have hle : ℵ_ (m : Ordinal) ≤ ℵ_ (n : Ordinal) :=
    aleph_le_aleph.mpr (Nat.cast_le.mpr hnm)
  exact h2.not_ge hle

/-- Under a uniform `ℵ_m` bound on requirement sizes, every vertex has at
most `ℵ_m` earlier neighbours in the due-requirement graph: the back set is
covered by the finitely many buckets `n < m`, each contributing at most
`ℵ_n · ℵ_m ≤ ℵ_m` points. -/
theorem mk_scheduleBack_le (G : Erdos1168.ScheduledStick.Schedule)
    {m : ℕ} (hbound : ∀ β n (S : G.family β n), #S.1 ≤ ℵ_ (m : Ordinal))
    (β : Vtx) : #(scheduleBack G β) ≤ ℵ_ (m : Ordinal) := by
  have hsub : scheduleBack G β ⊆
      ⋃ n : Fin m, ⋃ S : G.family β n.1, S.1 := by
    intro α hα
    obtain ⟨-, n, S, hαS⟩ := hα
    have hnm : n < m := lt_of_mem_family G hbound S
    exact mem_iUnion.mpr ⟨⟨n, hnm⟩, mem_iUnion.mpr ⟨S, hαS⟩⟩
  refine (mk_le_mk_of_subset hsub).trans ?_
  have hpiece : ∀ n : Fin m,
      #(⋃ S : G.family β n.1, S.1) ≤ ℵ_ (m : Ordinal) := by
    intro n
    have h1 := mk_iUnion_le_mul (fun S : G.family β n.1 => S.1)
      (fun S => hbound β n.1 S)
    have h2 : #(G.family β n.1) ≤ ℵ_ (n.1 : Ordinal) := G.small β n.1
    have h3 : ℵ_ (n.1 : Ordinal) ≤ ℵ_ (m : Ordinal) :=
      aleph_le_aleph.mpr (Nat.cast_le.mpr n.2.le)
    calc #(⋃ S : G.family β n.1, S.1)
        ≤ #(G.family β n.1) * ℵ_ (m : Ordinal) := h1
      _ ≤ ℵ_ (n.1 : Ordinal) * ℵ_ (m : Ordinal) := mul_le_mul' h2 le_rfl
      _ ≤ ℵ_ (m : Ordinal) * ℵ_ (m : Ordinal) := mul_le_mul' h3 le_rfl
      _ = ℵ_ (m : Ordinal) := mul_eq_self (aleph0_le_aleph _)
  have h2 := mk_iUnion_le_mul (fun n : Fin m => ⋃ S : G.family β n.1, S.1) hpiece
  calc #(⋃ n : Fin m, ⋃ S : G.family β n.1, S.1)
      ≤ #(Fin m) * ℵ_ (m : Ordinal) := h2
    _ = (m : Cardinal) * ℵ_ (m : Ordinal) := by rw [mk_fin]
    _ ≤ ℵ₀ * ℵ_ (m : Ordinal) := mul_le_mul' (natCast_le_aleph0) le_rfl
    _ ≤ ℵ_ (m : Ordinal) * ℵ_ (m : Ordinal) :=
        mul_le_mul' (aleph0_le_aleph _) le_rfl
    _ = ℵ_ (m : Ordinal) := mul_eq_self (aleph0_le_aleph _)

/-- **No uniformly bounded covering schedule.** If `G` covers every
`κ`-sized set, its requirements cannot all have size `≤ ℵ_m` for one fixed
`m`: greedily colour the due-requirement graph with `ℵ_{m+2}` colours, take
a `κ`-sized colour class `H`, and covering gives a requirement `S ⊆ H`
due at some `β ∈ H` — but every member of `S` is an earlier neighbour of
`β` in `H`, contradicting properness. -/
theorem no_bounded_schedule (G : Erdos1168.ScheduledStick.Schedule)
    (hcover : Erdos1168.ScheduledStick.Covers G) (m : ℕ) :
    ¬ ∀ β n (S : G.family β n), #S.1 ≤ ℵ_ (m : Ordinal) := by
  intro hbound
  have hltm : (m : Ordinal) < ((m + 1 : ℕ) : Ordinal) := by
    rw [Nat.cast_add_one]
    exact lt_add_one _
  obtain ⟨χ, hχ⟩ := exists_proper_colouring
    (scheduleBack G)
    (fun β => (mk_scheduleBack_le G hbound β).trans_lt
      (aleph_lt_aleph.mpr hltm))
    (fun {β α} hα => hα.1)
  have hι : #((Order.succ (ℵ_ (((m + 1 : ℕ)) : Ordinal))).ord.ToType) <
      ℵ_ (ω + 1) := by
    rw [mk_ord_toType, succ_aleph]
    exact aleph_lt_aleph.mpr (by
      simp only [← Order.succ_eq_add_one]
      exact Order.succ_lt_succ (natCast_lt_omega0 (m + 1)))
  obtain ⟨q, hq⟩ := exists_large_piece kappa_regular
    (S := (univ : Set Vtx)) (by rw [mk_univ]; exact mk_Vtx) hι
    (fun q : (Order.succ (ℵ_ (((m + 1 : ℕ)) : Ordinal))).ord.ToType =>
      χ ⁻¹' {q})
    (fun β _ => mem_iUnion.mpr ⟨χ β, by simp⟩)
    (fun q => subset_univ _)
  obtain ⟨β, hβH, n, S, hSH⟩ := hcover _ hq
  have hnm : n < m := lt_of_mem_family G hbound S
  have hSne : S.1.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hlt := G.large β n S
    rw [hne, Cardinal.mk_eq_zero _] at hlt
    exact (not_lt_of_gt ((aleph_pos _).trans (Order.lt_succ _))) hlt
  obtain ⟨α, hαS⟩ := hSne
  have hαH : χ α = q := Set.mem_singleton_iff.mp (hSH hαS)
  have hβq : χ β = q := Set.mem_singleton_iff.mp hβH
  have hαback : α ∈ scheduleBack G β :=
    ⟨G.below β n S hαS, n, S, hαS⟩
  exact hχ hαback (by rw [hαH, hβq])

/-- The same, for any fixed bound `μ < λ`. -/
theorem no_bounded_schedule_of_lt (G : Erdos1168.ScheduledStick.Schedule)
    (hcover : Erdos1168.ScheduledStick.Covers G) {μ : Cardinal.{0}}
    (hμ : μ < ℵ_ ω) :
    ¬ ∀ β n (S : G.family β n), #S.1 ≤ μ := by
  obtain ⟨m, hm⟩ := exists_aleph_nat_of_lt_aleph_omega hμ
  intro hbound
  exact no_bounded_schedule G hcover m (fun β n S => (hbound β n S).trans hm.le)

end Erdos1168.DegreeProfile

#print axioms Erdos1168.DegreeProfile.exists_proper_colouring
#print axioms Erdos1168.DegreeProfile.exists_large_piece
#print axioms Erdos1168.DegreeProfile.exists_witness_of_not_ramsey
#print axioms Erdos1168.DegreeProfile.small_degree_lt
#print axioms Erdos1168.DegreeProfile.small_degree_lt_aleph_omega
#print axioms Erdos1168.DegreeProfile.degree_profile
#print axioms Erdos1168.DegreeProfile.no_bounded_schedule
#print axioms Erdos1168.DegreeProfile.no_bounded_schedule_of_lt
