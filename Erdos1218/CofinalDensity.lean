module

public import Erdos1218.CaliberAtOmega
public import Erdos1218.OmittingChain

/-!
# From the cofinality of the cube to a coloring

A cofinal sequence in the size of the full binary cube gives an increasing
cover by small initial segments. If each small family misses a countable
pattern, the omitting-chain theorem turns this cover into a coloring.
Conversely, a universal family of size below the cofinality of the indexing
order prevents every such omitting chain, regardless of stage sizes.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.Caliber

universe u

def HasOmittingChain (I : Type u) (κ : Cardinal.{u}) : Prop :=
  ∃ F : κ.ord.ToType → Set (Set I), Monotone F ∧
    (∀ B : Set I, ∃ i, B ∈ F i) ∧ ∀ i, ¬ Universal ℵ₀ (F i)

theorem HasOmittingChain.negative {I : Type u} {κ : Cardinal.{u}}
    (h : HasOmittingChain I κ) : ¬ CardinalCountableColorRamsey κ := by
  obtain ⟨F, hm, hc, ho⟩ := h
  exact negative_of_omitting_chain κ F hm hc ho

private theorem bounded_rank {X : Type u} {κ : Cardinal.{u}}
    (rank : X → κ.ord.ToType) (hsmall : #X < κ.ord.cof) :
    ∃ i, ∀ x : X, rank x ≤ i := by
  by_contra! hn
  have hco : IsCofinal (range rank) := by
    intro i
    obtain ⟨x, hx⟩ := hn i
    exact ⟨rank x, mem_range_self x, hx.le⟩
  have hle := Order.cof_le hco
  rw [Ordinal.cof_toType] at hle
  exact hsmall.not_ge (hle.trans mk_range_le)

/-- Every covering chain captures a sufficiently small universal family
in a single stage. This also applies to arbitrarily large stages. -/
theorem no_chain_of_small_universal {I : Type u} {κ : Cardinal.{u}}
    {U : Set (Set I)} (hU : Universal ℵ₀ U) (hsmall : #U < κ.ord.cof) :
    ¬ HasOmittingChain I κ := by
  classical
  rintro ⟨F, hm, hc, ho⟩
  choose rank hr using fun x : U => hc x.1
  obtain ⟨i, hi⟩ := bounded_rank rank hsmall
  apply ho i
  intro D A hD
  obtain ⟨B, hB, hag⟩ := hU D A hD
  exact ⟨B, hm (hi ⟨B, hB⟩) (hr ⟨B, hB⟩), hag⟩

/-- Membership in the closure for the topology whose basic open sets
prescribe countably many bits. -/
def Approximates {I : Type u} (H : Set (Set I)) (B : Set I) : Prop :=
  ∀ D : Set I, #D ≤ ℵ₀ → ∃ C ∈ H, ∀ x ∈ D, x ∈ C ↔ x ∈ B

theorem closure_universal_iff {I : Type u} (H : Set (Set I)) :
    Universal ℵ₀ {B | Approximates H B} ↔ Universal ℵ₀ H := by
  constructor
  · intro h D A hD
    obtain ⟨B, hB, hag⟩ := h D A hD
    obtain ⟨C, hC, hc⟩ := hB D hD
    exact ⟨C, hC, fun x hx => (hc x hx).trans (hag x hx)⟩
  · intro h D A hD
    obtain ⟨B, hb, hag⟩ := h D A hD
    exact ⟨B, (fun _ _ => ⟨B, hb, fun _ _ => Iff.rfl⟩), hag⟩

/-- The stages need only cover a reference family H. Each total assignment
must be approximable on all countable supports from one small subset of H.
The resulting closures may have arbitrary cardinality. -/
theorem negative_of_small_approximations {I : Type u} {κ : Cardinal.{u}}
    (H : Set (Set I)) (stage : κ.ord.ToType → Set (Set I)) (hm : Monotone stage)
    (hc : ∀ B ∈ H, ∃ i, B ∈ stage i) (ho : ∀ i, ¬ Universal ℵ₀ (stage i))
    (ha : ∀ B : Set I, ∃ T ⊆ H, #T < κ.ord.cof ∧ Approximates T B) :
    ¬ CardinalCountableColorRamsey κ := by
  classical
  apply negative_of_omitting_chain κ (fun i => {B | Approximates (stage i) B})
  · intro i j hij B hB D hD
    obtain ⟨C, hC, hag⟩ := hB D hD
    exact ⟨C, hm hij hC, hag⟩
  · intro B
    obtain ⟨T, hTH, hsmall, ht⟩ := ha B
    choose rank hr using fun x : T => hc x.1 (hTH x.2)
    obtain ⟨i, hi⟩ := bounded_rank rank hsmall
    refine ⟨i, ?_⟩
    intro D hD
    obtain ⟨C, hC, hag⟩ := ht D hD
    exact ⟨C, hm (hi ⟨C, hC⟩) (hr ⟨C, hC⟩), hag⟩
  · intro i hi
    exact ho i ((closure_universal_iff (stage i)).mp hi)

/-- A cofinal sequence is supplied explicitly so that this lemma also
works with a nonminimal indexing order and a cube of size below θ. -/
theorem chain_of_cofinal_sequence {I : Type u} {κ θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hsize : #(Set I) ≤ θ)
    (s : κ.ord.ToType → θ.ord.ToType) (hm : Monotone s)
    (hc : IsCofinal (range s))
    (homit : ∀ U : Set (Set I), #U < θ → ¬ Universal ℵ₀ U) :
    HasOmittingChain I κ := by
  classical
  obtain ⟨rank⟩ := (Cardinal.le_def (Set I) θ.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hsize)
  let F (i : κ.ord.ToType) : Set (Set I) := {B | rank B ≤ s i}
  refine ⟨F, fun _ _ hij _ hB => le_trans hB (hm hij), ?_, ?_⟩
  · intro B
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc (rank B)
    exact ⟨i, hi⟩
  · intro i
    apply homit
    have hle : #(F i) ≤ #(Iic (s i)) := mk_le_of_injective
      (f := fun B : F i => (⟨rank B.1, B.2⟩ : Iic (s i)))
      (fun B C he => Subtype.ext (rank.injective (congrArg Subtype.val he)))
    have hlt := mk_Iic_lt (s i) (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hθ)
    rw [mk_ord_toType] at hlt
    exact lt_of_le_of_lt hle hlt

/-- Cofinality can be supplied as an unordered cofinal subset. Boundedness
of each prefix replaces a monotone enumeration of that subset. -/
theorem chain_of_cofinal_set {I : Type u} {κ θ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ ≤ θ) (hsize : #(Set I) ≤ θ)
    (hcof : θ.ord.cof = κ) (T : Set θ.ord.ToType) (ht : IsCofinal T) (hT : #T ≤ κ)
    (homit : ∀ U : Set (Set I), #U < θ → ¬ Universal ℵ₀ U) :
    HasOmittingChain I κ := by
  classical
  obtain ⟨rank⟩ := (Cardinal.le_def (Set I) θ.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hsize)
  obtain ⟨idx⟩ := (Cardinal.le_def T κ.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hT)
  let P (i : κ.ord.ToType) := {t : T // idx t ≤ i}
  have hpre (i : κ.ord.ToType) : #(P i) < κ := by
    have hle : #(P i) ≤ #(Iic i) := mk_le_of_injective
      (f := fun t : P i => (⟨idx t.1, t.2⟩ : Iic i))
      (fun _ _ e => Subtype.ext (idx.injective (congrArg Subtype.val e)))
    have hlt := mk_Iic_lt i (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hκ)
    rw [mk_ord_toType] at hlt
    exact lt_of_le_of_lt hle hlt
  let F (i : κ.ord.ToType) : Set (Set I) := {B | ∃ t : T, idx t ≤ i ∧ rank B ≤ t.1}
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j hij B
    rintro ⟨t, hi, hb⟩
    exact ⟨t, hi.trans hij, hb⟩
  · intro B
    obtain ⟨t, hmem, hb⟩ := ht (rank B)
    exact ⟨idx ⟨t, hmem⟩, ⟨t, hmem⟩, le_rfl, hb⟩
  · intro i
    let v (x : P i) : θ.ord.ToType := x.1.1
    obtain ⟨b, hb⟩ := bounded_rank v (by rw [hcof]; exact hpre i)
    have bound (B : F i) : rank B.1 ≤ b := by
      obtain ⟨t, hi, ht'⟩ := B.2
      exact ht'.trans (hb ⟨t, hi⟩)
    have hle : #(F i) ≤ #(Iic b) := mk_le_of_injective
      (f := fun B : F i => (⟨rank B.1, bound B⟩ : Iic b))
      (fun _ _ e => Subtype.ext (rank.injective (congrArg Subtype.val e)))
    have hlt := mk_Iic_lt b (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hθ)
    rw [mk_ord_toType] at hlt
    exact homit _ (lt_of_le_of_lt hle hlt)

/-- If the countable-box density equals the size of the full cube, the
negative relation holds at the cofinality of that size. -/
theorem negative_of_full_density {I : Type u} {θ : Cardinal.{u}}
    (hsize : #(Set I) = θ) (hθ : ℵ₀ ≤ θ) (hco : ℵ₀ ≤ θ.ord.cof)
    (hd : ∀ U : Set (Set I), Universal ℵ₀ U → θ ≤ #U) :
    ¬ CardinalCountableColorRamsey θ.ord.cof := by
  classical
  obtain ⟨T, ht, hT⟩ := Order.exists_cof_eq θ.ord.ToType
  rw [Ordinal.cof_toType] at hT
  exact (chain_of_cofinal_set hco hθ hsize.le rfl T ht hT.le
    (fun U hu hall => hu.not_ge (hd U hall))).negative

/-- If all total assignments fit into an infinite successor, the only
obstruction to the signed chain is a universal family of predecessor size. -/
theorem successor_chain_iff {I : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hsize : #(Set I) ≤ Order.succ μ) :
    HasOmittingChain I (Order.succ μ) ↔
      ¬ ∃ U : Set (Set I), #U ≤ μ ∧ Universal ℵ₀ U := by
  constructor
  · rintro hc ⟨U, hcard, hu⟩
    apply (fun h => no_chain_of_small_universal hu h hc)
    rw [(isRegular_succ hμ).cof_ord]
    exact lt_of_le_of_lt hcard (Order.lt_succ _)
  · intro hn
    apply chain_of_cofinal_sequence (hμ.trans (Order.le_succ μ)) hsize id monotone_id
    · intro i
      exact ⟨i, ⟨i, rfl⟩, le_rfl⟩
    · intro U hU hu
      exact hn ⟨U, Order.lt_succ_iff.mp hU, hu⟩

/-- Exact boundary of this coloring method at the local power equality. -/
theorem omega_chain_iff {I : Type} (hI : #I = OmegaLimit)
    (hpow : (2 : Cardinal.{0}) ^ OmegaLimit = Order.succ OmegaLimit) :
    HasOmittingChain I (Order.succ OmegaLimit) ↔
      (OmegaLimit < (2 : Cardinal.{0}) ^ ℵ₀ ∨
       ∀ n : ℕ, (2 : Cardinal.{0}) ^ ℵ_ (n : Ordinal) < OmegaLimit) := by
  have hs : #(Set I) ≤ Order.succ OmegaLimit := by rw [mk_set, hI, hpow]
  rw [successor_chain_iff (aleph0_le_aleph ω) hs, omega_universal_iff hI]
  classical
  constructor
  · intro hn
    by_cases hc : (2 : Cardinal.{0}) ^ ℵ₀ ≤ OmegaLimit
    · right
      intro n
      exact lt_of_not_ge (fun h => hn ⟨hc, n, h⟩)
    · exact Or.inl (lt_of_not_ge hc)
  · rintro (hc | hs') ⟨h, n, hn⟩
    · exact hc.not_ge h
    · exact (hs' n).not_ge hn

/-- In the strong-limit regime it suffices to cover an approximating
reference family of size at most λ⁺. Each individual total assignment
uses at most λ references to handle every countable restriction. -/
theorem negative_at_omega_of_local_approximation {I : Type} (hI : #I = OmegaLimit)
    (hlim : ∀ n : ℕ, (2 : Cardinal.{0}) ^ ℵ_ (n : Ordinal) < OmegaLimit)
    (H : Set (Set I)) (hH : #H ≤ Order.succ OmegaLimit)
    (ha : ∀ B : Set I, ∃ T ⊆ H, #T ≤ OmegaLimit ∧ Approximates T B) :
    ¬ CardinalCountableColorRamsey (Order.succ OmegaLimit) := by
  classical
  let κ := Order.succ OmegaLimit
  have homega : ℵ₀ ≤ OmegaLimit := aleph0_le_aleph ω
  have hk : ℵ₀ ≤ κ := homega.trans (Order.le_succ _)
  obtain ⟨rank⟩ := (Cardinal.le_def H κ.ord.ToType).mp
    (by simpa only [mk_ord_toType] using hH)
  let F (i : κ.ord.ToType) : Set (Set I) := {B | ∃ h : B ∈ H, rank ⟨B,h⟩ ≤ i}
  apply negative_of_small_approximations H F
  · intro i j hij B
    rintro ⟨hb, hr⟩
    exact ⟨hb, hr.trans hij⟩
  · intro B hb
    exact ⟨rank ⟨B,hb⟩, hb, le_rfl⟩
  · intro i
    have hf (B : F i) : B.1 ∈ H := B.2.choose
    have hle : #(F i) ≤ #(Iic i) := mk_le_of_injective
      (f := fun B : F i => (⟨rank ⟨B.1, hf B⟩, B.2.choose_spec⟩ : Iic i))
      (fun B C he => Subtype.ext (congrArg Subtype.val (rank.injective (congrArg Subtype.val he))))
    have hlt := mk_Iic_lt i (by rw [mk_ord_toType, type_toType])
      (by rw [mk_ord_toType]; exact hk)
    rw [mk_ord_toType] at hlt
    exact strong_limit_escape hI hlim _ (Order.lt_succ_iff.mp (lt_of_le_of_lt hle hlt))
  · intro B
    obtain ⟨T, hsub, hsmall, ht⟩ := ha B
    refine ⟨T, hsub, ?_, ht⟩
    rw [(isRegular_succ homega).cof_ord]
    exact hsmall.trans_lt (Order.lt_succ _)

/-- A small aleph index precludes a singular cardinal of large cofinality. -/
theorem cofinality_at_small_index (o : Ordinal.{u})
    (h : o.card < (ℵ_ o).ord.cof) : (ℵ_ o).ord.cof = ℵ_ o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    rw [aleph_zero]
    exact isRegular_aleph0.cof_ord
  | add_one o _ =>
    rw [← succ_aleph]
    exact (isRegular_succ (aleph0_le_aleph o)).cof_ord
  | limit o ho _ =>
    have he : (ℵ_ o).ord.cof = o.cof := by
      first | exact? | rw [ord_aleph]; exact?
    have hle : o.cof ≤ o.card := by exact?
    exact False.elim (h.not_ge (he.le.trans hle))

/-- If the power has a small aleph index, the full-density transfer
cannot target the first successor across a strict local power gap. -/
theorem cube_cof_ne_target_of_small_index {o : Ordinal.{0}}
    (hidx : o.card < Order.succ OmegaLimit)
    (hp : (2 : Cardinal.{0}) ^ OmegaLimit = ℵ_ o)
    (hgap : Order.succ OmegaLimit < (2 : Cardinal.{0}) ^ OmegaLimit) :
    ((2 : Cardinal.{0}) ^ OmegaLimit).ord.cof ≠ Order.succ OmegaLimit := by
  rw [hp] at hgap ⊢
  intro hc
  have hi : o.card < (ℵ_ o).ord.cof := by rwa [hc]
  exact hgap.ne (hc.symm.trans (cofinality_at_small_index o hi))

/-- A positive-arrow model requires a hard-to-approximate assignment for
every proposed reference family of successor size. -/
theorem obstruction_in_positive_model {I : Type} (hI : #I = OmegaLimit)
    (hlim : ∀ n : ℕ, (2 : Cardinal.{0}) ^ ℵ_ (n : Ordinal) < OmegaLimit)
    (hpos : CardinalCountableColorRamsey (Order.succ OmegaLimit))
    (H : Set (Set I)) (hH : #H ≤ Order.succ OmegaLimit) :
    ∃ B : Set I, ∀ T ⊆ H, #T ≤ OmegaLimit → ¬ Approximates T B := by
  classical
  by_contra! ha
  apply negative_at_omega_of_local_approximation hI hlim H hH _ hpos
  intro B
  obtain ⟨T, hsub, hs, ht⟩ := ha B
  exact ⟨T, hsub, hs, ht⟩

end Erdos1168.Caliber

#print axioms Erdos1168.Caliber.negative_of_full_density
#print axioms Erdos1168.Caliber.no_chain_of_small_universal
#print axioms Erdos1168.Caliber.chain_of_cofinal_sequence
#print axioms Erdos1168.Caliber.successor_chain_iff
#print axioms Erdos1168.Caliber.omega_chain_iff

#print axioms Erdos1168.Caliber.cube_cof_ne_target_of_small_index
#print axioms Erdos1168.Caliber.negative_at_omega_of_local_approximation
#print axioms Erdos1168.Caliber.obstruction_in_positive_model
#print axioms Erdos1168.Caliber.negative_of_small_approximations
