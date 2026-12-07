module

public import Erdos1218.CofinalDensity

/-!
# Countable-pattern closures at a strong limit of countable cofinality

At ℵω strong limit, closing a family of size at most ℵω preserves this
upper bound. For ℵω⁺ reference assignments, the part approximable from
subfamilies of size at most ℵω consequently has size at most ℵω⁺.
This computes the exact scope of the small-reference reduction.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.Caliber

def countableHull {I : Type} (H : Set (Set I)) : Set (Set I) :=
  {B | Approximates H B}

theorem approximates_mono {I : Type} {H K : Set (Set I)} {B : Set I}
    (h : H ⊆ K) (hb : Approximates H B) : Approximates K B := by
  intro D hd
  obtain ⟨C, hc, hag⟩ := hb D hd
  exact ⟨C, h hc, hag⟩

/-- A single countable test combines one obstruction for each summand. -/
theorem countableHull_iUnion {I : Type} (H : ℕ → Set (Set I)) :
    countableHull (⋃ n, H n) = ⋃ n, countableHull (H n) := by
  classical
  ext B
  rw [mem_iUnion]
  change Approximates (⋃ n, H n) B ↔ ∃ n, Approximates (H n) B
  constructor
  · intro hall
    by_contra! hn
    have miss (n : ℕ) : ∃ D : Set I, #D ≤ ℵ₀ ∧
        ∀ C ∈ H n, ¬ (∀ x ∈ D, x ∈ C ↔ x ∈ B) := by
      by_contra h
      apply hn n
      intro D hd
      by_contra hm
      exact h ⟨D, hd, fun C hc hag => hm ⟨C, hc, hag⟩⟩
    choose D hD hmiss using miss
    have hu := mk_iUnion_le_mul D hD
    rw [mk_nat, mul_eq_self le_rfl] at hu
    obtain ⟨C, hc, hag⟩ := hall _ hu
    obtain ⟨n, hc⟩ := mem_iUnion.mp hc
    exact hmiss n C hc (fun x hx => hag x (mem_iUnion.mpr ⟨n, hx⟩))
  · rintro ⟨n, hn⟩
    exact approximates_mono (subset_iUnion H n) hn

/-- Two coordinates with identical membership across H have identical
membership in every assignment approximable from H. -/
theorem mk_countableHull_le {I : Type} (H : Set (Set I)) :
    #(countableHull H) ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ #H) := by
  classical
  let sig (x : I) : Set H := {C | x ∈ C.1}
  have agrees (B : countableHull H) (x y : I) (he : sig x = sig y) :
      x ∈ B.1 ↔ y ∈ B.1 := by
    let D : Set I := {x, y}
    have hf : D.Finite := by dsimp [D]; simp
    let : Fintype D := hf.fintype
    obtain ⟨C, hC, hag⟩ := B.2 D (Cardinal.lt_aleph0_of_finite D).le
    have hs : x ∈ C ↔ y ∈ C := Set.ext_iff.mp he (⟨C, hC⟩ : H)
    exact (hag x (by simp [D])).symm.trans (hs.trans (hag y (by simp [D])))
  let code (B : countableHull H) : Set (Set H) := sig '' B.1
  have hinj : Function.Injective code := by
    intro B C he
    apply Subtype.ext
    ext x
    have memCode (Y : countableHull H) : sig x ∈ code Y ↔ x ∈ Y.1 := by
      exact ⟨fun ⟨y, hy, hs⟩ => (agrees Y y x hs).mp hy, fun hx => ⟨x, hx, rfl⟩⟩
    exact (memCode B).symm.trans ((Set.ext_iff.mp he (sig x)).trans (memCode C))
  simpa only [mk_set] using mk_le_of_injective hinj

/-- Countable closure preserves the cardinal upper bound ℵω under strong limit. -/
theorem mk_countableHull_le_omega {I : Type}
    (hsl : ∀ μ : Cardinal.{0}, μ < OmegaLimit → (2 : Cardinal.{0}) ^ μ < OmegaLimit)
    (H : Set (Set I)) (hH : #H ≤ OmegaLimit) : #(countableHull H) ≤ OmegaLimit := by
  classical
  obtain ⟨idx⟩ := (Cardinal.le_def H Slot).mp (by simpa only [mk_ord_toType] using hH)
  let K (n : ℕ) : Set (Set I) := {B | ∃ hb : B ∈ H, idx ⟨B,hb⟩ < cut n}
  have hk (n : ℕ) : #(K n) ≤ ℵ_ (n : Ordinal) := by
    rw [← mk_Iio_cut n]
    exact mk_le_of_injective
      (f := fun B : K n => (⟨idx ⟨B.1, B.2.choose⟩, B.2.choose_spec⟩ : Iio (cut n)))
      (fun _ _ he => Subtype.ext (congrArg (fun h : H => h.1) (idx.injective (congrArg Subtype.val he))))
  have hcover : H = ⋃ n, K n := by
    ext B
    constructor
    · intro hb
      obtain ⟨n, hn⟩ := exists_lt_cut (idx ⟨B,hb⟩)
      exact mem_iUnion.mpr ⟨n, hb, hn⟩
    · intro hb
      obtain ⟨_, hmem, _⟩ := mem_iUnion.mp hb
      exact hmem
  rw [hcover, countableHull_iUnion]
  have hpiece (n : ℕ) : #(countableHull (K n)) ≤ OmegaLimit := by
    have hlt : #(K n) < OmegaLimit := lt_of_le_of_lt (hk n)
      (aleph_lt_aleph.mpr (natCast_lt_omega0 n))
    exact (mk_countableHull_le _).trans (hsl _ (hsl _ hlt)).le
  have hu := mk_iUnion_le_mul _ hpiece
  rw [mk_nat] at hu
  have hl : ℵ₀ ≤ OmegaLimit := aleph0_le_aleph ω
  exact hu.trans ((mul_le_mul' hl le_rfl).trans (mul_eq_self hl).le)

/-- The assignments approachable from at most ℵω references inside a
fixed family of size at most ℵω⁺ form a set of size at most ℵω⁺. -/
theorem mk_small_approximable_le {I : Type}
    (hsl : ∀ μ : Cardinal.{0}, μ < OmegaLimit → (2 : Cardinal.{0}) ^ μ < OmegaLimit)
    (H : Set (Set I)) (hH : #H ≤ Order.succ OmegaLimit) :
    #({B : Set I | ∃ T ⊆ H, #T ≤ OmegaLimit ∧ Approximates T B} : Set (Set I)) ≤
      Order.succ OmegaLimit := by
  classical
  let κ := Order.succ OmegaLimit
  have hl : ℵ₀ ≤ OmegaLimit := aleph0_le_aleph ω
  have hk : ℵ₀ ≤ κ := hl.trans (Order.le_succ _)
  obtain ⟨rank⟩ := (Cardinal.le_def H κ.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hH)
  let F (i : κ.ord.ToType) : Set (Set I) := {B | ∃ h : B ∈ H, rank ⟨B,h⟩ ≤ i}
  have hf (i : κ.ord.ToType) : #(F i) ≤ OmegaLimit := by
    have hle : #(F i) ≤ #(Iic i) := mk_le_of_injective
      (f := fun B : F i => (⟨rank ⟨B.1, B.2.choose⟩, B.2.choose_spec⟩ : Iic i))
      (fun _ _ he => Subtype.ext (congrArg (fun h : H => h.1) (rank.injective (congrArg Subtype.val he))))
    have hlt := mk_Iic_lt i (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hk)
    rw [mk_ord_toType] at hlt
    exact Order.lt_succ_iff.mp (lt_of_le_of_lt hle hlt)
  have hsub : {B : Set I | ∃ T ⊆ H, #T ≤ OmegaLimit ∧ Approximates T B} ⊆
      ⋃ i, countableHull (F i) := by
    rintro B ⟨T, hTH, hsmall, hb⟩
    let f (t : T) := rank ⟨t.1,hTH t.2⟩
    have ht : #T < κ.ord.cof := by
      rw [(isRegular_succ hl).cof_ord]
      exact hsmall.trans_lt (Order.lt_succ _)
    obtain ⟨i, hi⟩ := bounded_rank_of_small_domain f ht
    apply mem_iUnion.mpr
    refine ⟨i, approximates_mono ?_ hb⟩
    intro C hc
    exact ⟨hTH hc, hi ⟨C,hc⟩⟩
  have hu := mk_iUnion_le_mul _ (fun i => mk_countableHull_le_omega hsl (F i) (hf i))
  rw [mk_ord_toType] at hu
  exact (mk_le_mk_of_subset hsub).trans (hu.trans
    ((mul_le_mul' le_rfl (Order.le_succ OmegaLimit)).trans (mul_eq_self hk).le))

/-- For an alphabet of size ℵω strong limit the reference-family
hypothesis is exactly the local power equality. -/
theorem local_approximation_iff_power {I : Type} (hI : #I = OmegaLimit)
    (hsl : ∀ μ : Cardinal.{0}, μ < OmegaLimit → (2 : Cardinal.{0}) ^ μ < OmegaLimit) :
    (∃ H : Set (Set I), #H ≤ Order.succ OmegaLimit ∧
      ∀ B : Set I, ∃ T ⊆ H, #T ≤ OmegaLimit ∧ Approximates T B) ↔
      (2 : Cardinal.{0}) ^ OmegaLimit = Order.succ OmegaLimit := by
  classical
  constructor
  · rintro ⟨H, hh, hall⟩
    have hu : {B : Set I | ∃ T ⊆ H, #T ≤ OmegaLimit ∧ Approximates T B} = Set.univ :=
      Set.eq_univ_of_forall hall
    have hle := mk_small_approximable_le hsl H hh
    rw [hu, mk_univ, mk_set, hI] at hle
    exact le_antisymm hle (Order.succ_le_of_lt (Cardinal.cantor _))
  · intro hp
    refine ⟨Set.univ, ?_, ?_⟩
    · rw [mk_univ, mk_set, hI, hp]
    · intro B
      refine ⟨{B}, Set.subset_univ _, ?_, ?_⟩
      · rw [mk_singleton]
        exact (one_le_aleph0.trans (aleph0_le_aleph ω))
      · intro D _
        exact ⟨B, by simp, fun _ _ => Iff.rfl⟩

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.countableHull_iUnion
#print axioms Erdos1168.Caliber.mk_countableHull_le_omega
#print axioms Erdos1168.Caliber.mk_small_approximable_le
#print axioms Erdos1168.Caliber.local_approximation_iff_power
