module

public import Erdos1218.LargeFiberReduction

/-! # Sharpness at the countable threshold
Injectively color the predecessors of each countable ordinal. A countable
center set has an upper bound, where every positive fiber has at most one
member. All off-diagonal edges are positive and there is no monochromatic
triangle. This witnesses the necessity of uncountability in the local
sparse-trace implication.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique

private abbrev Vert := (Order.succ (ℵ₀ : Cardinal.{0})).ord.ToType

private noncomputable def predIndex (y : Vert) : Iio y ↪ ℕ :=
  ((Cardinal.le_def _ _).mp (by
    rw [mk_nat]
    exact Order.lt_succ_iff.mp (Erdos1218.EHR.mk_Iio_toType_lt y))).some

private noncomputable def orderedIndex (x y : Vert) : ℕ :=
  if h : x < y then predIndex y ⟨x,h⟩ + 1 else 0

private noncomputable def predColor : Sym2 Vert → ℕ :=
  Sym2.lift ⟨fun x y => orderedIndex (min x y) (max x y),
    fun x y => by simp only [min_comm x y,max_comm x y]⟩

private theorem predColor_of_lt {x y : Vert} (h : x < y) :
    predColor s(x,y) = predIndex y ⟨x,h⟩ + 1 := by
  change orderedIndex (min x y) (max x y) = _
  rw [min_eq_left h.le, max_eq_right h.le]
  exact dif_pos h

private theorem eq_of_predColor {x x' y : Vert} (hx : x < y) (hx' : x' < y)
    (he : predColor s(x,y) = predColor s(x',y)) : x = x' := by
  rw [predColor_of_lt hx,predColor_of_lt hx'] at he
  exact congrArg Subtype.val ((predIndex y).injective (Nat.succ.inj he))

/-- On ω₁, even fibers of size at most one into every countable center set
(at a suitable outsider) are compatible with failure of both alternatives. -/
theorem countable_sparse_trace_counterexample :
    ∃ c : Sym2 (Order.succ (ℵ₀ : Cardinal.{0})).ord.ToType → ℕ,
      NoPositiveTriangle c ∧ HasSparseTraces c ℵ₀ Set.univ ∧
      ∀ B, ZeroOn c B → #B ≤ 1 := by
  classical
  refine ⟨predColor,?_,?_,?_⟩
  · intro n x y z hxy hxz hyz e₁ e₂ e₃
    rcases lt_or_gt_of_ne hxy with h | h
    · rcases lt_or_gt_of_ne hyz with t | t
      · exact hxy (eq_of_predColor (h.trans t) t (e₂.trans e₃.symm))
      · have e : predColor s(z,y) = n+1 := by rw [Sym2.eq_swap]; exact e₃
        exact hxz (eq_of_predColor h t (e₁.trans e.symm))
    · rcases lt_or_gt_of_ne hxz with t | t
      · exact hxy (eq_of_predColor t (h.trans t) (e₂.trans e₃.symm))
      · have e : predColor s(y,x) = predColor s(z,x) := by
          exact (congrArg predColor (Sym2.eq_swap : s(y,x) = s(x,y))).trans
            ((e₁.trans e₂.symm).trans (congrArg predColor (Sym2.eq_swap : s(x,z) = s(z,x))))
        exact hyz (eq_of_predColor h t e)
  · intro D _ hD
    have bounded : ∃ y : Vert, ∀ x ∈ D, x < y := by
      by_contra! hh
      have hco : IsCofinal D := fun y => hh y
      have hc := Order.cof_le hco
      rw [Ordinal.cof_toType, (isRegular_succ (le_rfl : ℵ₀ ≤ (ℵ₀ : Cardinal.{0}))).cof_ord] at hc
      exact (Order.lt_succ (ℵ₀ : Cardinal.{0})).not_ge (hc.trans hD)
    obtain ⟨y,hy⟩ := bounded
    refine ⟨y,mem_univ y,fun h => (hy y h).false,1,by simp,0,?_⟩
    intro n _
    apply mk_le_one_iff_set_subsingleton.mpr
    intro x hx z hz
    exact eq_of_predColor (hy x hx.1) (hy z hz.1) (hx.2.trans hz.2.symm)
  · intro B hB
    apply mk_le_one_iff_set_subsingleton.mpr
    intro x hx y hy
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact Nat.succ_ne_zero _ ((predColor_of_lt hlt).symm.trans (hB x hx y hy h))
    · exact Nat.succ_ne_zero _ ((predColor_of_lt hgt).symm.trans (hB y hy x hx hgt.ne))

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.countable_sparse_trace_counterexample
