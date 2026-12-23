module

public import Erdos1218.PrescribedEndpoints

/-!
# A large-fiber criterion for the successor partition relation

This formalizes the disjoint-pool argument in the research note
`PrescribedLargeColorFibers.md` (PR #51). Deleting the union of all small
fibers leaves a whole rainbow fan in one of the pools. The multiplicity
threshold may be singular and may vary with the set of centers and endpoint.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique

variable {V : Type} (c : Sym2 V → ℕ)

def NoPositiveTriangle : Prop :=
  ∀ (n : ℕ) (x y z : V), x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
    c s(x,z) = n+1 → c s(y,z) = n+1 → False

/-- A sequence of centers, with their positive row colors, ending at y. -/
def HasFan (D : Set V) (y : V) : Prop :=
  ∃ (x : ℕ ↪ V) (n : ℕ ↪ ℕ), (∀ i, x i ∈ D) ∧
    (∀ i, c s(x i,y) = n i + 1) ∧
    ∀ i j, i < j → c s(x i,x j) = n i + 1

/-- Amplify a local covering property by taking μ disjoint pools.
The endpoint may choose the deletion after seeing their union. -/
theorem amplify_pools {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (A : Set V)
    (Q : Set V → V → Prop)
    (mono : ∀ {S T : Set V} {y}, S ⊆ T → Q S y → Q T y)
    (localPool : ∀ R ⊆ A, ∃ P ⊆ R, #P ≤ μ ∧ ∀ y ∈ R, y ∉ P → Q P y) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D →
      ∀ E : Set V, #E < μ → Q (D \ E) y := by
  classical
  let J := μ.ord.ToType
  let rest (j : J) (p : ∀ i : J, i < j → Set V) :=
    A \ ⋃ i : Iio j, p i.1 i.2
  let step (j : J) (p : ∀ i : J, i < j → Set V) :=
    (localPool (rest j p) (fun _ h => h.1)).choose
  let P : J → Set V := wellFounded_lt.fix step
  have hp (j : J) : P j = step j (fun i _ => P i) := WellFounded.fix_eq wellFounded_lt step j
  have spec (j : J) :
      P j ⊆ rest j (fun i _ => P i) ∧ #(P j) ≤ μ ∧
      ∀ y ∈ rest j (fun i _ => P i), y ∉ P j → Q (P j) y := by
    have h := (localPool (rest j (fun i _ => P i)) (fun _ h => h.1)).choose_spec
    change step j (fun i _ => P i) ⊆ _ ∧ #(step j (fun i _ => P i)) ≤ μ ∧
      ∀ y ∈ _, y ∉ step j (fun i _ => P i) → Q (step j (fun i _ => P i)) y at h
    rwa [← hp j] at h
  have separate {i j : J} (h : i < j) {x : V} (hi : x ∈ P i) (hj : x ∈ P j) : False :=
    ((spec j).1 hj).2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  let D := ⋃ j, P j
  have hsize := Erdos1218.EHR.mk_iUnion_le_mul P (fun j => (spec j).2.1)
  rw [show #J = μ from mk_ord_toType μ, mul_eq_self hμ] at hsize
  refine ⟨D, iUnion_subset fun j x hx => ((spec j).1 hx).1, hsize, ?_⟩
  intro y hy hout E hE
  have untouched : ∃ j, ∀ x ∈ P j, x ∉ E := by
    by_contra! hh
    choose z hz he using hh
    let f (i : J) : E := ⟨z i, he i⟩
    have hf : Function.Injective f := by
      intro i j eq
      have h : z i = z j := congrArg Subtype.val eq
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (separate hij (hz i) (h.symm ▸ hz j)).elim
      · exact hij
      · exact (separate hij (hz j) (h ▸ hz i)).elim
    have hle := Cardinal.mk_le_of_injective hf
    exact hE.not_ge ((mk_ord_toType μ).ge.trans hle)
  obtain ⟨j,hj⟩ := untouched
  have hrest : y ∈ rest j (fun i _ => P i) := by
    refine ⟨hy, ?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hout (mem_iUnion.mpr ⟨i.1,hi⟩)
  exact mono (fun x hx => ⟨mem_iUnion.mpr ⟨j,hx⟩,hj x hx⟩)
    ((spec j).2.2 y hrest (fun h => hout (mem_iUnion.mpr ⟨j,h⟩)))

/-- For each endpoint outside a single small set, its fans survive any
endpoint-dependent deletion of fewer than μ centers. -/
theorem fans_after_small_deletions {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (A : Set V) (hit : ∀ B ⊆ A, μ < #B → ¬ ZeroOn c B) (htri : NoPositiveTriangle c) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D →
      ∀ E : Set V, #E < μ → HasFan c (D \ E) y := by
  apply amplify_pools hμ A (HasFan c)
  · rintro S T y h ⟨x,n,hx,hyx,hxx⟩
    exact ⟨x,n,fun i => h (hx i),hyx,hxx⟩
  · intro R hR
    exact prescribed_rainbow_endpoints c hμ R (fun B hB => hit B (hB.trans hR)) htri

/-- The positive color n+1 as seen from y into D. -/
def fiber (D : Set V) (y : V) (n : ℕ) : Set V := {x | x ∈ D ∧ c s(x,y) = n+1}

/-- A single center set works at every smaller cardinal scale. Every color of
the selected fan has more than θ representatives in D. -/
theorem fans_with_large_fibers {μ : Cardinal.{0}} (hμ : ℵ₀ < μ)
    (A : Set V) (hit : ∀ B ⊆ A, μ < #B → ¬ ZeroOn c B) (htri : NoPositiveTriangle c) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D → ∀ θ : Cardinal.{0}, θ < μ →
      ∃ (x : ℕ ↪ V) (n : ℕ ↪ ℕ), (∀ i, x i ∈ D) ∧
        (∀ i, c s(x i,y) = n i + 1 ∧ θ < #(fiber c D y (n i))) ∧
        ∀ i j, i < j → c s(x i,x j) = n i + 1 := by
  classical
  obtain ⟨D,hd,hsize,pack⟩ := fans_after_small_deletions c hμ.le A hit htri
  refine ⟨D,hd,hsize,?_⟩
  intro y hy hout θ hθ
  let small (n : ℕ) : Set V := if #(fiber c D y n) ≤ θ then fiber c D y n else ∅
  have hs (n : ℕ) : #(small n) ≤ θ := by
    dsimp only [small]
    split
    · assumption
    · simp
  have bound := Erdos1218.EHR.mk_iUnion_le_mul small hs
  rw [mk_nat] at bound
  have hcard : #(⋃ n, small n) < μ :=
    lt_of_le_of_lt (bound.trans ((mul_le_mul' (le_max_left ℵ₀ θ) (le_max_right ℵ₀ θ)).trans
      (mul_eq_self (le_max_left ℵ₀ θ)).le)) (max_lt_iff.mpr ⟨hμ,hθ⟩)
  obtain ⟨x,n,hx,he,hxx⟩ := pack y hy hout _ hcard
  refine ⟨x,n,fun i => (hx i).1,fun i => ⟨he i,?_⟩,hxx⟩
  by_contra! hle
  apply (hx i).2
  exact mem_iUnion.mpr ⟨n i, by simpa only [small, ite_eq_left hle] using
    (show x i ∈ fiber c D y (n i) from ⟨(hx i).1,he i⟩)⟩

/-- Every small pool has an outsider for which all sufficiently large color
indices have bounded multiplicity. Both bounds may depend on the outsider. -/
def HasSparseTraces (μ : Cardinal.{0}) (A : Set V) : Prop :=
  ∀ D ⊆ A, #D ≤ μ → ∃ y ∈ A, y ∉ D ∧ ∃ θ : Cardinal.{0}, θ < μ ∧
    ∃ m : ℕ, ∀ n, m ≤ n → #(fiber c D y n) ≤ θ

theorem large_zero_of_sparse_traces {μ : Cardinal.{0}} (hμ : ℵ₀ < μ)
    (A : Set V) (hs : HasSparseTraces c μ A) (htri : NoPositiveTriangle c) :
    ∃ B ⊆ A, μ < #B ∧ ZeroOn c B := by
  classical
  by_contra! hit
  obtain ⟨D,hD,hd,large⟩ := fans_with_large_fibers c hμ A hit htri
  obtain ⟨y,hy,hout,θ,hθ,m,hm⟩ := hs D hD hd
  obtain ⟨_,n,_,hn,_⟩ := large y hy hout θ hθ
  have hf : ∃ i, m ≤ n i := by
    by_contra! hb
    let f (i : ℕ) : Fin m := ⟨n i,hb i⟩
    have inj : Function.Injective f := fun _ _ e => n.injective (congrArg Fin.val e)
    have h := Cardinal.mk_le_of_injective inj
    rw [mk_nat, mk_fin] at h
    exact natCast_lt_aleph0.not_ge h
  obtain ⟨i,hi⟩ := hf
  exact (hn i).2.not_ge (hm _ hi)

/-- Exact successor-cardinal reduction for the partition statement. -/
theorem cardinalCountableColorRamsey_iff_sparse_traces {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    CardinalCountableColorRamsey (Order.succ μ) ↔
      ∀ c : Sym2 (Order.succ μ).ord.ToType → ℕ, NoPositiveTriangle c →
        ∃ A, HasSparseTraces c μ A := by
  classical
  constructor
  · intro ram c htri
    rcases ram c with ⟨A,hz,ha⟩ | ⟨n,x,y,z,hxy,hxz,hyz,h₁,h₂,h₃⟩
    · refine ⟨A,?_⟩
      intro D hd hD
      have outside : ∃ y ∈ A, y ∉ D := by
        by_contra! hh
        have hle := (mk_le_mk_of_subset hh).trans hD
        rw [ha] at hle
        exact (Order.lt_succ μ).not_ge hle
      obtain ⟨y,hy,hyD⟩ := outside
      refine ⟨y,hy,hyD,0,lt_of_le_of_lt zero_le hμ,0,?_⟩
      intro n _
      have hempty : fiber c D y n = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxy : x ≠ y := fun e => hyD (e ▸ hx.1)
        exact Nat.succ_ne_zero n (hx.2.symm.trans (hz x (hd hx.1) y hy hxy))
      simp [hempty]
    · exact (htri n x y z hxy hxz hyz h₁ h₂ h₃).elim
  · intro red c
    by_cases ht : NoPositiveTriangle c
    · obtain ⟨A,hs⟩ := red c ht
      obtain ⟨B,_,hb,hz⟩ := large_zero_of_sparse_traces c hμ A hs ht
      exact Or.inl ⟨B,hz,le_antisymm ((mk_set_le B).trans (mk_ord_toType _).le)
        (Order.succ_le_of_lt hb)⟩
    · unfold NoPositiveTriangle at ht
      push Not at ht
      exact Or.inr (by simpa only [and_true] using ht)

/-- The sparse-region existence statement in exactly the cardinal of Erdős #1168. -/
theorem erdos1168_iff_sparse_traces :
    CardinalCountableColorRamsey (ℵ_ (Ordinal.omega0 + 1) : Cardinal.{0}) ↔
      ∀ c : Sym2 (ℵ_ (Ordinal.omega0 + 1) : Cardinal.{0}).ord.ToType → ℕ,
        NoPositiveTriangle c → ∃ A, HasSparseTraces c (ℵ_ Ordinal.omega0) A := by
  rw [← succ_aleph]
  exact cardinalCountableColorRamsey_iff_sparse_traces (by simp)

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.fans_after_small_deletions
#print axioms Erdos1168.RainbowClique.fans_with_large_fibers
#print axioms Erdos1168.RainbowClique.large_zero_of_sparse_traces
#print axioms Erdos1168.RainbowClique.cardinalCountableColorRamsey_iff_sparse_traces

#print axioms Erdos1168.RainbowClique.erdos1168_iff_sparse_traces
