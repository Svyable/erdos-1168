module

public import Erdos1218.RadoReduction

/-! # Local edge calculations for convex role compression

These lemmas are the finite-order core of the paper argument in
research/CONVEX-ROLE-COMPRESSION.md. The convex tree, signed-caliber
thinning, and global cardinal compression are not formalized here.
Fresh Lean replay is required.
-/

@[expose] public section

namespace Erdos1168.ConvexRoleCompression

open Erdos1168.RadoReduction

variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

def mapTriple (f : X → Y) (p : Triple X) : Triple Y :=
  (f p.1, f p.2.1, f p.2.2)

/-- Distinct cross roles turn all weak quotient inequalities into
strict inequalities, preserving a directed Rado edge. -/
theorem forward_map_of_role_separated (f : X → Y) (hf : Monotone f)
    {p q : Triple X} (hp : p.1 ≤ p.2.1)
    (h : Forward p q)
    (h₁ : f p.2.1 ≠ f q.1) (h₂ : f q.1 ≠ f p.2.2)
    (h₃ : f p.2.2 ≠ f q.2.1) :
    Forward (mapTriple f p) (mapTriple f q) := by
  have hA : f p.2.1 < f q.1 := lt_of_le_of_ne (hf h.2.1.le) h₁
  have hB : f q.1 < f p.2.2 := lt_of_le_of_ne (hf h.2.2.1.le) h₂
  have hC : f p.2.2 < f q.2.1 := lt_of_le_of_ne (hf h.2.2.2.le) h₃
  exact ⟨(hf hp).trans_lt hA, hA, hB, hC⟩

/-- In the AB|C pattern a directed edge would identify two
different roles inside the child containing q's first pair. -/
theorem no_forward_of_first_pair_role (f : X → Y) (hf : Monotone f)
    {p q : Triple X} (hq : f q.1 = f q.2.1)
    (hsep : f p.2.2 ≠ f q.1) (h : Forward p q) : False := by
  apply hsep
  apply le_antisymm
  · exact (hf h.2.2.2.le).trans hq.ge
  · exact hf h.2.2.1.le

/-- In the A|BC pattern a directed edge would identify two
different roles inside the child containing p's last pair. -/
theorem no_forward_of_last_pair_role (f : X → Y) (hf : Monotone f)
    {p q : Triple X} (hp : f p.2.1 = f p.2.2)
    (hsep : f q.1 ≠ f p.2.1) (h : Forward p q) : False := by
  apply hsep
  apply le_antisymm
  · exact (hf h.2.2.1.le).trans hp.ge
  · exact hf h.2.1.le

end Erdos1168.ConvexRoleCompression

#print axioms Erdos1168.ConvexRoleCompression.forward_map_of_role_separated
#print axioms Erdos1168.ConvexRoleCompression.no_forward_of_first_pair_role
#print axioms Erdos1168.ConvexRoleCompression.no_forward_of_last_pair_role
