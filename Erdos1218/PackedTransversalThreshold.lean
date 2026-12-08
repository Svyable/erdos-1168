module

public import Erdos1218.AsymmetricTransversalThreshold

/-! Disjoint refinement and maximal-cardinal packing at the same threshold. -/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1168.TransversalSharpness

/-- A family of at most κ sets of size at least κ has pairwise disjoint
subsets of size exactly κ, for every infinite cardinal κ (including singular
ones). This is a pure cardinal refinement lemma. -/
theorem exists_disjoint_cardinal_refinement {I V : Type}
    (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (W : I → Set V) (hW : ∀ i, κ ≤ #(W i)) :
    ∃ U : I → Set V, (∀ i, U i ⊆ W i) ∧
      (∀ i, #(U i) = κ) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) := by
  classical
  let L := κ.ord.ToType
  let D := I × L
  have hD : #D ≤ κ := by
    change #(I × L) ≤ κ
    rw [Cardinal.mk_prod, mk_ord_toType]
    simpa only [Cardinal.lift_id] using (mul_le_mul' hI (le_refl κ)).trans (mul_eq_self hκ).le
  have hDL : #D ≤ #L := by rw [mk_ord_toType]; exact hD
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hDL
  let R : D → D → Prop := fun d b => e d < e b
  have wf : WellFounded R := InvImage.wf e (show WellFounded ((· < ·) : L → L → Prop) from wellFounded_lt)
  let used (d : D) (prev : ∀ b : D, R b d → V) : Set V :=
    Set.range (fun b : {b : D // R b d} => prev b.1 b.2)
  have hused (d : D) (prev : ∀ b : D, R b d → V) : #(used d prev) < κ := by
    let emb : {b : D // R b d} → Set.Iio (e d) := fun b => ⟨e b.1, b.2⟩
    have hinj : Function.Injective emb := by
      intro a b hab
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val hab)
    exact (mk_range_le.trans (Cardinal.mk_le_of_injective hinj)).trans_lt
      (Erdos1218.EHR.mk_Iio_toType_lt (e d))
  have fresh (d : D) (prev : ∀ b : D, R b d → V) :
      ∃ x ∈ W d.1, x ∉ used d prev := by
    by_contra! h
    exact (not_le_of_gt (hused d prev)) ((hW d.1).trans (mk_le_mk_of_subset h))
  let step (d : D) (prev : ∀ b : D, R b d → V) : V :=
    (fresh d prev).choose
  let g : D → V := wf.fix step
  have hg (d : D) : g d = step d (fun b _ => g b) :=
    WellFounded.fix_eq wf step d
  have hmem (d : D) : g d ∈ W d.1 := by
    rw [hg d]
    exact (fresh d (fun b _ => g b)).choose_spec.1
  have havoid (d : D) : g d ∉ used d (fun b _ => g b) := by
    rw [hg d]
    exact (fresh d (fun b _ => g b)).choose_spec.2
  have hlt (a b : D) (hab : R a b) : g a ≠ g b := by
    intro he
    exact havoid b ⟨⟨a,hab⟩,he⟩
  have hinj : Function.Injective g := by
    intro a b he
    by_contra hn
    have hne : e a ≠ e b := fun h => hn (e.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt a b h he
    · exact hlt b a h he.symm
  let U (i : I) : Set V := Set.range (fun t : L => g (i,t))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    rintro _ ⟨t,rfl⟩
    exact hmem (i,t)
  · intro i
    have h : Function.Injective (fun t : L => g (i,t)) := by
      intro a b hab
      exact congrArg Prod.snd (hinj hab)
    change #(Set.range (fun t : L => g (i,t))) = κ
    rw [Cardinal.mk_range_eq _ h, mk_ord_toType]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a,ha⟩ ⟨b,hb⟩
    exact hij (congrArg Prod.fst (hinj (ha.trans hb.symm)))

/-- Strong version: blocks may overlap, and one asks for κ pairwise
vertex-disjoint transversals, encoded by one jointly injective map. -/
def PackedTransversalProperty (μ ν θ κ : Cardinal.{0}) : Prop :=
  ∀ (V : Type) (W : θ.ord.ToType → Set V) (c : Sym2 V → ℕ),
    (∀ i, κ ≤ #(W i)) →
    (∀ i j, i < j → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ μ) →
    (∀ i j, j < i → ∀ x ∈ W j,
      #({y : V | y ∈ W i ∧ c s(y,x) = 0} : Set V) ≤ ν) →
    ∃ f : κ.ord.ToType × θ.ord.ToType → V,
      Function.Injective f ∧ (∀ t i, f (t,i) ∈ W i) ∧
      ∀ t i j, i < j → c s(f (t,i), f (t,j)) ≠ 0


/-- Removing disjointness and requiring a full packing of κ transversals
does not increase the exact threshold, for infinite κ. -/
theorem packed_transversal_iff (μ ν θ κ : Cardinal.{0})
    (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hθ : ℵ₀ ≤ θ) (hκ : ℵ₀ ≤ κ) :
    PackedTransversalProperty μ ν θ κ ↔
      (Order.succ (Order.succ μ) ≤ κ ∧ Order.succ θ ≤ κ) ∨
      (ν < κ ∧ θ ≤ κ) := by
  constructor
  · intro h
    have hsingle : AsymmetricTransversalProperty μ ν θ κ := by
      intro V W c hW _ hback hfor
      obtain ⟨f,hf,hm,hp⟩ := h V W c hW hback hfor
      have hne : κ ≠ 0 := ne_of_gt (Cardinal.aleph0_pos.trans_le hκ)
      let t := Classical.choice (Cardinal.nonempty_ord_toType hne)
      exact ⟨fun i => f (t,i), fun i j he => congrArg Prod.snd (hf he),
        hm t, hp t⟩
    exact (asymmetric_transversal_iff μ ν θ κ hμ hν hθ).mp hsingle
  · intro h V W c hW hback hfor
    classical
    have hθκ : θ ≤ κ := by
      rcases h with h | h
      · exact (Order.le_succ θ).trans h.2
      · exact h.2
    let I := θ.ord.ToType
    let L := κ.ord.ToType
    have hLI : #(L × I) ≤ κ := by
      rw [Cardinal.mk_prod, mk_ord_toType, mk_ord_toType]
      simpa only [Cardinal.lift_id] using (mul_le_mul' (le_refl κ) hθκ).trans (mul_eq_self hκ).le
    obtain ⟨U,hU,hcard,hdis⟩ := exists_disjoint_cardinal_refinement κ hκ hLI
      (fun p : L × I => W p.2) (fun p => hW p.2)
    have hsingle := (asymmetric_transversal_iff μ ν θ κ hμ hν hθ).mpr h
    have hex (t : L) : ∃ f : I → V, Function.Injective f ∧
        (∀ i, f i ∈ U (t,i)) ∧ ∀ i j, i < j → c s(f i,f j) ≠ 0 := by
      apply hsingle V (fun i => U (t,i)) c (fun i => (hcard (t,i)).ge)
      · intro i j hij
        exact hdis (t,i) (t,j) (fun he => hij (congrArg Prod.snd he))
      · intro i j hij x hx
        exact (mk_le_mk_of_subset (show {y : V | y ∈ U (t,i) ∧ c s(y,x) = 0} ⊆
          {y : V | y ∈ W i ∧ c s(y,x) = 0} from fun _ hy => ⟨hU (t,i) hy.1,hy.2⟩)).trans
          (hback i j hij x (hU (t,j) hx))
      · intro i j hij x hx
        exact (mk_le_mk_of_subset (show {y : V | y ∈ U (t,i) ∧ c s(y,x) = 0} ⊆
          {y : V | y ∈ W i ∧ c s(y,x) = 0} from fun _ hy => ⟨hU (t,i) hy.1,hy.2⟩)).trans
          (hfor i j hij x (hU (t,j) hx))
    choose g hg using hex
    let f (p : L × I) : V := g p.1 p.2
    refine ⟨f, ?_, fun t i => hU (t,i) ((hg t).2.1 i),
      fun t i j hij => (hg t).2.2 i j hij⟩
    intro p q he
    by_contra hn
    have hq : f q ∈ U q := (hg q.1).2.1 q.2
    have hp : f p ∈ U p := (hg p.1).2.1 p.2
    exact (Set.disjoint_left.mp (hdis p q hn)) hp (he ▸ hq)

end Erdos1168.TransversalSharpness

#print axioms Erdos1168.TransversalSharpness.exists_disjoint_cardinal_refinement
#print axioms Erdos1168.TransversalSharpness.packed_transversal_iff
