module

public import Erdos1218.LargeFiberReduction

/-!
# A common color sequence for large endpoint fibers

When the continuum is at most μ, the number of countable sequences of colors
is at most μ. Thin the endpoints once after choosing an increasing sequence
for each of them. This formalizes the endpoint synchronization in the note
`PrescribedLargeColorFibers.md` and gives a negative-arrow criterion at ℵω⁺.
The center set and color sequence are shared; individual neighbors may vary.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.RainbowClique

/-- One increasing sequence works on more than μ endpoints for all the
prescribed multiplicity bounds at once. -/
theorem common_large_fiber_schedule {V : Type} (c : Sym2 V → ℕ) {μ : Cardinal.{0}}
    (hcont : (2 : Cardinal.{0}) ^ ℵ₀ ≤ μ) (θ : ℕ → Cardinal.{0}) (hθ : ∀ i, θ i < μ)
    (A : Set V) (hA : μ < #A) (hit : ∀ T ⊆ A, μ < #T → ¬ ZeroOn c T)
    (ht : NoPositiveTriangle c) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∃ B ⊆ A \ D, μ < #B ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ y ∈ B, ∀ i, θ i < #(fiber c D y (f i)) := by
  classical
  have hμ := (Cardinal.cantor ℵ₀).trans_le hcont
  obtain ⟨D,hd,hD,large⟩ := fans_with_large_fibers c hμ A hit ht
  let E := A \ D
  have hE : μ < #E := by
    by_contra! h
    have hsub : A ⊆ D ∪ E := fun x hx => by
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · exact Or.inr ⟨hx,hxD⟩
    exact hA.not_ge ((mk_le_mk_of_subset hsub).trans ((mk_union_le _ _).trans
      ((add_le_add hD h).trans (add_eq_self hμ.le).le)))
  have next (y : E) (i low : ℕ) : ∃ k, low < k ∧ θ i < #(fiber c D y.1 k) := by
    obtain ⟨_,n,_,hn,_⟩ := large y.1 y.2.1 y.2.2 (θ i) (hθ i)
    have hex : ∃ j, low < n j := by
      by_contra! h
      let g (j : ℕ) : Fin (low+1) := ⟨n j,Nat.lt_succ_of_le (h j)⟩
      have hg : Function.Injective g := fun _ _ e => n.injective (congrArg Fin.val e)
      have hh := mk_le_of_injective hg
      rw [mk_nat, mk_fin] at hh
      exact natCast_lt_aleph0.not_ge hh
    obtain ⟨j,hj⟩ := hex
    exact ⟨n j,hj,(hn j).2⟩
  let f (y : E) : ℕ → ℕ := Nat.rec ((next y 0 0).choose)
    (fun i prev => (next y (i+1) prev).choose)
  have mono (y : E) : StrictMono (f y) :=
    strictMono_nat_of_lt_succ fun i => (next y (i+1) (f y i)).choose_spec.1
  have bound (y : E) (i : ℕ) : θ i < #(fiber c D y.1 (f y i)) := by
    cases i with
    | zero => exact (next y 0 0).choose_spec.2
    | succ i => exact (next y (i+1) (f y i)).choose_spec.2
  have codes : #(ℕ → ℕ) ≤ μ := by
    simp only [mk_arrow, mk_nat, Cardinal.lift_id]
    calc
      ℵ₀ ^ ℵ₀ ≤ ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ :=
        Cardinal.power_le_power_right (Cardinal.cantor _).le
      _ = 2 ^ ℵ₀ := by rw [← power_mul, mul_eq_self le_rfl]
      _ ≤ μ := hcont
  let cell (g : ℕ → ℕ) : Set V := {y | ∃ hy : y ∈ E, f ⟨y,hy⟩ = g}
  have cover : E ⊆ ⋃ g, cell g := fun y hy => mem_iUnion.mpr ⟨f ⟨y,hy⟩,hy,rfl⟩
  have some_large : ∃ g, μ < #(cell g) := by
    by_contra! h
    have hle := mk_iUnion_le_mul cell h
    exact hE.not_ge ((mk_le_mk_of_subset cover).trans (hle.trans
      ((mul_le_mul' codes le_rfl).trans (mul_eq_self hμ.le).le)))
  obtain ⟨g,hg⟩ := some_large
  obtain ⟨z⟩ := mk_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hg))
  obtain ⟨hzE,hfg⟩ := z.2
  refine ⟨D,hd,hD,cell g,fun _ h => h.choose,hg,g,hfg ▸ mono ⟨z.1,hzE⟩,?_⟩
  rintro y ⟨hy,he⟩ i
  exact he ▸ bound ⟨y,hy⟩ i

/-- Exact negative form in the small-continuum regime. The whole countable
schedule is fixed before the endpoint y is selected from B. -/
theorem erdos1168_negative_iff_common_schedule
    (hcont : (2 : Cardinal.{0}) ^ ℵ₀ ≤ ℵ_ ω) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω+1) : Cardinal.{0}) ↔
    ∃ c : Sym2 Vtx → ℕ, NoPositiveTriangle c ∧
      ∀ A : Set Vtx, #A = ℵ_ (ω+1) →
        ∃ D ⊆ A, #D ≤ ℵ_ ω ∧ ∃ B ⊆ A \ D, #B = ℵ_ (ω+1) ∧
          ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ y ∈ B, ∀ i : ℕ,
            ℵ_ (i : Ordinal) < #(fiber c D y (f i)) := by
  classical
  have full (T : Set Vtx) (h : ℵ_ ω < #T) : #T = ℵ_ (ω+1) :=
    le_antisymm ((mk_set_le T).trans mk_Vtx.le)
      (succ_aleph_omega ▸ Order.succ_le_of_lt h)
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨c,hc⟩ := not_forall.mp hn
    have htri : NoPositiveTriangle c := fun n x y z hxy hxz hyz h1 h2 h3 =>
      hc (Or.inr ⟨n,x,y,z,hxy,hxz,hyz,h1,h2,h3⟩)
    refine ⟨c,htri,?_⟩
    intro A hA
    have hbig : ℵ_ ω < #A := by rw [hA, ← succ_aleph_omega]; exact Order.lt_succ _
    have hit : ∀ T ⊆ A, ℵ_ ω < #T → ¬ ZeroOn c T :=
      fun T _ ht hz => hc (Or.inl ⟨T,hz,full T ht⟩)
    obtain ⟨D,hd,hD,B,hb,hB,f,hf,hfib⟩ := common_large_fiber_schedule c hcont
      (fun i : ℕ => ℵ_ (i : Ordinal)) (fun i => aleph_lt_aleph.mpr (natCast_lt_omega0 i))
      A hbig hit htri
    exact ⟨D,hd,hD,B,hb,full B hB,f,hf,hfib⟩
  · rintro ⟨c,htri,per⟩ ram
    rcases ram c with ⟨A,hz,hA⟩ | ⟨n,x,y,z,hxy,hxz,hyz,h1,h2,h3⟩
    · obtain ⟨D,hd,_,B,hb,hB,f,_,hf⟩ := per A hA
      have pos : 0 < #B := by rw [hB]; exact aleph_pos _
      obtain ⟨w⟩ := mk_ne_zero_iff.mp pos.ne'
      obtain ⟨y,hy⟩ := w
      have empty : fiber c D y (f 0) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxy : x ≠ y := fun e => (hb hy).2 (e ▸ hx.1)
        exact Nat.succ_ne_zero _ (hx.2.symm.trans (hz x (hd hx.1) y (hb hy).1 hxy))
      have h := hf y hy 0
      simpa [empty] using h
    · exact htri n x y z hxy hxz hyz h1 h2 h3

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.common_large_fiber_schedule
#print axioms Erdos1168.RainbowClique.erdos1168_negative_iff_common_schedule
