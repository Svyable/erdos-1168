module

public import Erdos1218.AdaptiveLinks

/-! # A sharp extension test for binary edge labels

For an arbitrary family of binary cuts, failure of extension forces
every binary sequence to occur. For first differences this is also
sufficient. The diagonal argument uses only earlier bits of the path.
-/

@[expose] public section

open Cardinal Ordinal Set Erdos1218.EHR

namespace Erdos1168.AdaptiveLinks

variable {V : Type}

/-- A proposed star assigns one label to each old vertex. A clash must
use the same label on the old edge and on both new edges. -/
def Blocks (S : Set V) (edge : V → V → ℕ → Prop) : Prop :=
  ∀ b : V → ℕ, ∃ x ∈ S, ∃ z ∈ S, edge x z (b x) ∧ b x = b z

/-- Missing one sequence gives an explicit safe row, by picking a
coordinate of disagreement independently at every old vertex. -/
theorem covers_cube {S : Set V} {edge : V → V → ℕ → Prop}
    (block : Blocks S edge) (code : V → ℕ → Bool)
    (cut : ∀ x ∈ S, ∀ z ∈ S, ∀ m, edge x z m → code x m ≠ code z m) :
    ∀ p : ℕ → Bool, ∃ x ∈ S, code x = p := by
  classical
  intro p
  by_contra! miss
  have pick (x : V) : ∃ i, x ∈ S → code x i ≠ p i := by
    by_cases h : x ∈ S
    · by_contra! he
      exact miss x h (funext fun i => (he i).2)
    exact ⟨0,fun e => (h e).elim⟩
  choose b hb using pick
  obtain ⟨x,hx,z,hz,e,eq⟩ := block b
  have h₁ := hb x hx
  have h₂ := hb z hz
  rw [← eq] at h₂
  have h₃ := cut x hx z hz _ e
  cases h : p (b x) <;> simp [h] at h₁ h₂ <;> exact h₃ (h₁.trans h₂.symm)

def Split (code : V → ℕ → Bool) (x z : V) (m : ℕ) : Prop :=
  (∀ i < m, code x i = code z i) ∧ code x m ≠ code z m

theorem split_triangle_free (code : V → ℕ → Bool) (x z y : V) (m : ℕ)
    (a : Split code x z m) (b : Split code x y m) (d : Split code z y m) : False := by
  have h := a.2
  have k := b.2
  cases e : code x m <;> simp [e] at h k <;> exact d.2 (h.trans k.symm)

/-- The result holds even with repeated or missing codes. -/
theorem split_blocks_iff (S : Set V) (code : V → ℕ → Bool) :
    Blocks S (Split code) ↔ ∀ p : ℕ → Bool, ∃ x ∈ S, code x = p := by
  classical
  refine ⟨fun h => covers_cube h code (fun _ _ _ _ _ e => e.2),?_⟩
  intro full b
  let step (m : ℕ) (prev : ∀ i, i < m → Bool) :=
    if ∃ z ∈ S, b z = m ∧ (∀ i (hi : i < m), code z i = prev i hi) ∧ code z m = false
    then true else false
  let path : ℕ → Bool := wellFounded_lt.fix step
  obtain ⟨x,hx,hcode⟩ := full path
  let m := b x
  have eq : path m = step m (fun i _ => path i) := WellFounded.fix_eq wellFounded_lt step m
  unfold step at eq
  split at eq
  · rename_i yes
    obtain ⟨z,hz,hb,agree,last⟩ := yes
    refine ⟨x,hx,z,hz,⟨?_,?_⟩,hb.symm⟩
    · intro i hi
      rw [hcode]
      exact (agree i hi).symm
    · change code x m ≠ code z m
      rw [hcode,eq,last]
      decide
  · rename_i no
    exact (no ⟨x,hx,rfl,fun i _ => congrFun hcode i,(congrFun hcode m).trans eq⟩).elim

/-- Injective codes give exactly one old label to every distinct pair. -/
theorem split_unique (code : V → ℕ → Bool) (inj : Function.Injective code)
    {x z : V} (ne : x ≠ z) : ∃! m, Split code x z m := by
  classical
  have sep : ∃ i, code x i ≠ code z i := by
    by_contra! h
    exact ne (inj (funext h))
  let m := Nat.find sep
  have s : Split code x z m :=
    ⟨fun i hi => not_not.mp (Nat.find_min sep hi),Nat.find_spec sep⟩
  refine ⟨m,s,?_⟩
  intro i si
  exact le_antisymm (le_of_not_gt fun h => s.2 (si.1 _ h))
    (le_of_not_gt fun h => si.2 (s.1 _ h))

/-- Same complete link, two legal histories with opposite extension
behaviour. Both use every label. The extendible one omits the cylinder 01. -/
theorem two_histories :
    ∃ a d : (ℕ → Bool) → ℕ → Bool, Function.Injective a ∧ Function.Injective d ∧
      (∀ n, ∃ x z, Split a x z n ∧ Split d x z n) ∧
      Blocks univ (Split a) ∧ ¬ Blocks univ (Split d) := by
  let d (p : ℕ → Bool) : ℕ → Bool
    | 0 => p 0
    | n+1 => if p 0 then p (n+1) else p n
  have keep (p : ℕ → Bool) (h : p 0 = true) : d p = p := by
    funext i
    cases i <;> simp [d,h]
  have inj : Function.Injective d := by
    intro p q e
    have eq : p 0 = q 0 := congrFun e 0
    cases h : p 0 with
    | true => exact (keep p h).symm.trans (e.trans (keep q (eq.symm.trans h)))
    | false =>
      funext i
      simpa [d,h,eq.symm.trans h] using congrFun e (i+1)
  refine ⟨id,d,Function.injective_id,inj,?_,
    (split_blocks_iff _ _).mpr (fun p => ⟨p,mem_univ _,rfl⟩),?_⟩
  · intro n
    let x := fun _ : ℕ => true
    let z := fun i : ℕ => decide (i ≠ n)
    have s : Split id x z n :=
      ⟨fun i hi => by simp [x,z,hi.ne],by simp [x,z]⟩
    refine ⟨x,z,s,?_⟩
    cases n with
    | zero => exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,s.2⟩
    | succ m =>
      have h : z 0 = true := by simp [z]
      unfold Split
      rw [keep x rfl,keep z h]
      exact s
  · intro bad
    obtain ⟨p,_,hp⟩ := (split_blocks_iff _ _).mp bad (fun n => decide (n ≠ 0))
    have h : p 0 = false := congrFun hp 0
    simpa [d,h] using congrFun hp 1

/-- At any failed construction, one host colour withstands every binary
cut representation of its base labels. Every binary code occurs more
than θ times among earlier neighbours of the proposed vertex. -/
theorem robust_cube (g : Sym2 Vtx → ℕ) {r : Vtx → Row} {j : Vtx} (stop : Stuck g r j)
    (y : Vtx) (fresh : ∀ i < j, (r i).v ≠ y)
    (θ : Cardinal.{0}) (small : θ < ℵ_ ω) :
    ∃ n : ℕ, ∀ code : Vtx → ℕ → Bool,
      (∀ x z, x < z → z < j → (r x).slot = (r z).slot →
        g s((r x).v,(r z).v) = n+1 →
        code x ((r z).label x) ≠ code z ((r z).label x)) →
      ∀ p : ℕ → Bool, θ < #{x : Vtx | x < j ∧ g s((r x).v,y) = n+1 ∧ code x = p} := by
  obtain ⟨n,trap⟩ := robust_clash g stop y fresh θ small
  refine ⟨n,?_⟩
  intro code cut p
  by_contra! few
  let E := {x : Vtx | x < j ∧ g s((r x).v,y) = n+1 ∧ code x = p}
  let S := {x : Vtx | x < j ∧ g s((r x).v,y) = n+1 ∧ x ∉ E}
  let edge (x z : Vtx) (m : ℕ) :=
    x < z ∧ (r x).slot = (r z).slot ∧ g s((r x).v,(r z).v) = n+1 ∧ m = (r z).label x
  have block : Blocks S edge := by
    intro b
    obtain ⟨x,z,hx,hz,u,v,slot,_,a,d,e,l,t⟩ := trap E few b
    exact ⟨x,⟨hx.trans hz,a,u⟩,z,⟨hz,d,v⟩,⟨hx,slot,e,l⟩,l.trans t.symm⟩
  have sep : ∀ x ∈ S, ∀ z ∈ S, ∀ m, edge x z m → code x m ≠ code z m := by
    rintro x _ z hz _ ⟨lt,slot,base,rfl⟩
    exact cut x z lt hz.1 slot base
  obtain ⟨x,hx,eq⟩ := covers_cube block code sep p
  exact hx.2.2 ⟨hx.1,hx.2.1,eq⟩

end Erdos1168.AdaptiveLinks

#print axioms Erdos1168.AdaptiveLinks.split_blocks_iff
#print axioms Erdos1168.AdaptiveLinks.two_histories
#print axioms Erdos1168.AdaptiveLinks.robust_cube
