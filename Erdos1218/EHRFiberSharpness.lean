module

public import Erdos1218.LargeFiberReduction
public import Erdos1218.LocalArithmetic

/-!
The Erdős–Hajnal–Rado coloring gives the boundary example for the multiplicity
threshold. Above the entire center set, the n-th positive fiber lies in the
n-th backward row, of size at most aleph n. The single local power equality
suffices to enumerate the construction's requirements.
-/

public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.RainbowClique

theorem ehr_bounds_at_outsider
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ∃ c : Sym2 Vtx → ℕ, NoPositiveTriangle c ∧
      (∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn c A) ∧
      ∀ D : Set Vtx, #D ≤ ℵ_ ω → ∃ y : Vtx,
        (∀ x ∈ D, x < y) ∧ ∀ n : ℕ, #(fiber c D y n) ≤ ℵ_ (n : Ordinal) := by
  classical
  obtain ⟨idx⟩ := (Cardinal.le_def Req Vtx).mp (mk_Req_le_of_power_eq hpow)
  refine ⟨colouring idx,no_triangle idx,?_,?_⟩
  · intro A hA hz
    obtain ⟨x,hx,y,hy,ne,hpos⟩ := exists_positive idx A hA
    exact (Nat.ne_of_gt hpos) (hz x hx y hy ne)
  · intro D hD
    have bounded : ∃ y : Vtx, ∀ x ∈ D, x < y := by
      by_contra! h
      have hco : IsCofinal D := fun y => h y
      have hc := Order.cof_le hco
      rw [Ordinal.cof_toType, ← succ_aleph_omega,
        (isRegular_succ (aleph0_le_aleph ω)).cof_ord] at hc
      exact (Order.lt_succ _).not_ge (hc.trans hD)
    obtain ⟨y,hy⟩ := bounded
    refine ⟨y,hy,?_⟩
    intro n
    have sub : fiber (colouring idx) D y n ⊆ R idx y n := by
      intro x hx
      have he := hx.2
      rw [colouring_mk idx (hy x hx.1)] at he
      exact mem_R_of_edge idx he
    exact (mk_le_mk_of_subset sub).trans (rows idx y n).2.1

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.ehr_bounds_at_outsider
