module

public import Erdos1218.RainbowClique
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Prescribed endpoints from one small set of vertices
A tree of finite choices collects all centers needed for all endpoints in A.
The same set of at most μ centers works for every remaining vertex of A.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1168.RainbowClique

variable {V : Type} (c : Sym2 V → ℕ)

/-- Every endpoint outside a single small set admits an ω-sequence inside that
set. Each row has one positive color, including its edge to the endpoint. -/
theorem small_set_of_centers {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (A : Set V) (hit : ∀ S ⊆ A, μ < #S → ¬ ZeroOn c S) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D →
      ∃ (x : ℕ ↪ V) (n : ℕ → ℕ), (∀ i, x i ∈ D) ∧
        (∀ i, c s(x i,y) = n i + 1) ∧
        ∀ i j, i < j → c s(x i,x j) = n i + 1 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨v, _⟩
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  have localCover (S : Set V) : ∃ M ⊆ S, #M ≤ μ ∧
      ∀ y ∈ S, y ∈ A → y ∉ M → ∃ x ∈ M, ∃ n, y ∈ star c S x n := by
    obtain ⟨M, hm, hz, hcov⟩ := exists_zero_cover c (S ∩ A)
    refine ⟨M, hm.trans inter_subset_left, le_of_not_gt (fun h => hit M (hm.trans inter_subset_right) h hz), ?_⟩
    intro y hS hA hn
    obtain ⟨x,hx,n,hy⟩ := hcov y ⟨hS,hA⟩ hn
    exact ⟨x,hx,n,hy.1.1,hy.2⟩
  choose M hsub small cover using localCover
  let K := μ.ord.ToType
  have emb (S : Set V) : Nonempty (M S ↪ K) :=
    (Cardinal.le_def _ _).mp (by simpa only [K, mk_ord_toType] using small S)
  let f (S : Set V) (i : K) : V :=
    if h : ∃ x : M S, (emb S).some x = i then h.choose.1 else v
  have index (S : Set V) (x : M S) : f S ((emb S).some x) = x.1 := by
    have h : ∃ z : M S, (emb S).some z = (emb S).some x := ⟨x,rfl⟩
    simp only [f, dif_pos h]
    exact congrArg Subtype.val ((emb S).some.injective h.choose_spec)
  let R : List (K × ℕ) → Set V := List.rec A
    (fun k _ S => star c S (f S k.1) k.2)
  have sub (t : List (K × ℕ)) : R t ⊆ A := by
    induction t with
    | nil => exact Subset.rfl
    | cons k t ih => exact fun _ h => ih h.1
  let D := ⋃ t, M (R t)
  have ht : #(List (K × ℕ)) ≤ μ := by
    apply (mk_list_le_max _).trans
    apply max_le hμ
    rw [mk_prod, mk_nat]
    simp only [K, mk_ord_toType, Cardinal.lift_id]
    exact (mul_le_mul' le_rfl hμ).trans (mul_eq_self hμ).le
  refine ⟨D, iUnion_subset fun t => (hsub _).trans (sub t),
    (Erdos1218.EHR.mk_iUnion_le_mul _ (fun t => small (R t))).trans
      ((mul_le_mul' ht le_rfl).trans (mul_eq_self hμ).le), ?_⟩
  intro y hy hyD
  let Node := {t : List (K × ℕ) // y ∈ R t}
  have step (t : Node) : ∃ k : K × ℕ, f (R t.1) k.1 ∈ M (R t.1) ∧ y ∈ R (k :: t.1) := by
    have hnot : y ∉ M (R t.1) := fun h => hyD (mem_iUnion.mpr ⟨t.1,h⟩)
    obtain ⟨x,hx,n,hn⟩ := cover _ y t.2 hy hnot
    let z : M (R t.1) := ⟨x,hx⟩
    refine ⟨((emb _).some z,n), ?_, ?_⟩
    · simpa only [index] using hx
    · change y ∈ star c (R t.1) (f _ ((emb _).some z)) n
      simpa only [index] using hn
  choose k hM next using step
  let t : ℕ → Node := Nat.rec ⟨[],hy⟩ fun _ a => ⟨k a :: a.1,next a⟩
  let x (i : ℕ) := f (R (t i).1) (k (t i)).1
  let n (i : ℕ) := (k (t i)).2
  have hR (i : ℕ) : R (t (i+1)).1 = star c (R (t i).1) (x i) (n i) := rfl
  have hm : Antitone (fun i => R (t i).1) := antitone_nat_of_succ_le fun i => by
    change R (t (i+1)).1 ⊆ R (t i).1
    rw [hR]
    exact fun _ h => h.1
  have pair {i j : ℕ} (h : i < j) : x i ≠ x j ∧ c s(x i,x j) = n i + 1 := by
    have hmem : x j ∈ R (t j).1 := hsub _ (hM (t j))
    have hj : x j ∈ R (t (i+1)).1 := hm (show i+1 ≤ j from h) hmem
    rw [hR] at hj
    exact hj.2
  have inj : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((pair h').1 h).elim
    · exact h'
    · exact ((pair h').1 h.symm).elim
  refine ⟨⟨x,inj⟩,n,fun i => mem_iUnion.mpr ⟨(t i).1,hM (t i)⟩, ?_, fun _ _ h => (pair h).2⟩
  intro i
  have h := (t (i+1)).2
  rw [hR] at h
  exact h.2.2

/-- Triangle-freeness forces distinct row colors, witnessed already by the
triangle on two centers and their common prescribed endpoint. -/
theorem prescribed_rainbow_endpoints {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (A : Set V) (hit : ∀ S ⊆ A, μ < #S → ¬ ZeroOn c S)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False) :
    ∃ D ⊆ A, #D ≤ μ ∧ ∀ y ∈ A, y ∉ D →
      ∃ (x : ℕ ↪ V) (n : ℕ ↪ ℕ), (∀ i, x i ∈ D) ∧
        (∀ i, c s(x i,y) = n i + 1) ∧
        ∀ i j, i < j → c s(x i,x j) = n i + 1 := by
  obtain ⟨D,hd,hμD,h⟩ := small_set_of_centers c hμ A hit
  refine ⟨D,hd,hμD,?_⟩
  intro y hy hnot
  obtain ⟨x,n,hx,he,hpair⟩ := h y hy hnot
  have ne (i : ℕ) : x i ≠ y := fun e => hnot (e ▸ hx i)
  have diff {i j : ℕ} (hij : i < j) : n i ≠ n j := fun e =>
    htri _ _ _ _ (fun eq => hij.ne (x.injective eq)) (ne i) (ne j)
      (hpair i j hij) (he i) (e ▸ he j)
  have inj : Function.Injective n := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff h e).elim
    · exact h
    · exact (diff h e.symm).elim
  exact ⟨x,⟨n,inj⟩,hx,he,hpair⟩

/-- A concrete obstruction to a proposed #1168 witness. If every small set
of centers in A has an outsider seeing only bounded colors into it, then some
set of size greater than μ is zero-homogeneous, provided positive triangles
are absent. -/
theorem large_zero_of_bounded_traces {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (htri : ∀ n x y z, x ≠ y → x ≠ z → y ≠ z → c s(x,y) = n+1 →
      c s(x,z) = n+1 → c s(y,z) = n+1 → False) (A : Set V)
    (htrace : ∀ D ⊆ A, #D ≤ μ → ∃ y ∈ A, y ∉ D ∧
      ∃ m : ℕ, ∀ x ∈ D, c s(x,y) ≤ m) :
    ∃ B ⊆ A, μ < #B ∧ ZeroOn c B := by
  classical
  by_contra! hit
  obtain ⟨D,hd,hsize,ends⟩ := prescribed_rainbow_endpoints c hμ A hit htri
  obtain ⟨y,hy,hout,m,hm⟩ := htrace D hd hsize
  obtain ⟨x,n,hx,he,_⟩ := ends y hy hout
  let f (i : ℕ) : Fin (m+1) := ⟨n i, by
    have h := hm _ (hx i)
    rw [he i] at h
    omega⟩
  have hi : Function.Injective f := fun _ _ e => n.injective (congrArg Fin.val e)
  have h := Cardinal.mk_le_of_injective hi
  rw [mk_nat, mk_fin] at h
  exact natCast_lt_aleph0.not_ge h

end Erdos1168.RainbowClique

#print axioms Erdos1168.RainbowClique.small_set_of_centers
#print axioms Erdos1168.RainbowClique.prescribed_rainbow_endpoints

#print axioms Erdos1168.RainbowClique.large_zero_of_bounded_traces
