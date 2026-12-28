module

public import Erdos1218.PatternCompactness

/-! # Finite critical graphs with edge-dependent colour budgets

A budget k allows labels 0 through k. Delete an arbitrary edge of a
minimal failure and colour the rest once. Each possible label for the
missing edge forces a different common neighbour, with both arms in
the same finite graph and carrying that label.
-/

@[expose] public section

open Cardinal Ordinal Set Filter Erdos1218.EHR Erdos1168.RainbowClique

namespace Erdos1168.EdgeBudgets

abbrev Edge := Sym2 Vtx

def Safe (F : Set Edge) (b : Edge → ℕ) : Prop :=
  ∀ x y z : Vtx, x ≠ y → x ≠ z → y ≠ z →
    s(x,y) ∈ F → s(x,z) ∈ F → s(y,z) ∈ F →
    b s(x,y) = b s(x,z) → b s(x,y) = b s(y,z) → False

def Paint (w : Edge → ℕ) (F : Set Edge) (b : Edge → ℕ) : Prop :=
  (∀ e ∈ F, b e ≤ w e) ∧ Safe F b

def Fits (w : Edge → ℕ) (F : Set Edge) : Prop := ∃ b, Paint w F b

/-- No consistency between different finite colourings is required. -/
theorem finite_to_global (w : Edge → ℕ) (G : Set Edge)
    (h : ∀ F : Finset Edge, (F : Set Edge) ⊆ G → Fits w F) : Fits w G := by
  classical
  let I := Finset Edge
  let U : Ultrafilter I := Ultrafilter.of atTop
  have choices (i : I) : ∃ b, Paint w (↑i ∩ G) b := by
    have fin := i.finite_toSet.inter_of_left G
    simpa only [Fits,Set.Finite.coe_toFinset] using
      h fin.toFinset (by rw [Set.Finite.coe_toFinset]; exact inter_subset_right)
  choose c hc using choices
  have seen (e : Edge) : ∀ᶠ i : I in U, e ∈ i :=
    ((eventually_ge_atTop ({e} : I)).filter_mono
      (Ultrafilter.of_le _)).mono fun _ he => he (Finset.mem_singleton_self _)
  have pick (e : Edge) : ∃ n, n ≤ w e ∧ (e ∈ G → ∀ᶠ i : I in U, c i e = n) := by
    by_cases he : e ∈ G
    · have lim : ∀ᶠ i : I in U, ∃ n ∈ {k | k ≤ w e}, c i e = n :=
        (seen e).mono fun i hi => ⟨c i e,(hc i).1 e ⟨hi,he⟩,rfl⟩
      obtain ⟨n,hn,eq⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_le_nat _)).mp lim
      exact ⟨n,hn,fun _ => eq⟩
    exact ⟨0,Nat.zero_le _,fun h' => (he h').elim⟩
  choose b bound stable using pick
  refine ⟨b,fun e _ => bound e,?_⟩
  intro x y z ne nx ny a d f eq eq'
  have agree (e : Edge) (he : e ∈ G) : ∀ᶠ i : I in U, e ∈ (↑i ∩ G : Set Edge) ∧ c i e = b e :=
    ((seen e).and (stable e he)).mono fun _ h' => ⟨⟨h'.1,he⟩,h'.2⟩
  obtain ⟨i,⟨ha,ea⟩,⟨hd,ed⟩,hf,ef⟩ :=
    ((agree _ a).and ((agree _ d).and (agree _ f))).exists
  exact (hc i).2 x y z ne nx ny ha hd hf (ea.trans (eq.trans ed.symm))
    (ea.trans (eq'.trans ef.symm))

def Critical (w : Edge → ℕ) (F : Finset Edge) : Prop :=
  ¬ Fits w F ∧ ∀ H : Finset Edge, H ⊂ F → Fits w H

theorem shrink (w : Edge → ℕ) (F : Finset Edge) (bad : ¬ Fits w F) :
    ∃ H ⊆ F, Critical w H := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : ∀ H : Finset Edge, H ⊂ F → Fits w H
    · exact ⟨F,Finset.Subset.refl _,bad,h⟩
    push Not at h
    obtain ⟨T,ht,hb⟩ := h
    obtain ⟨H,hh,crit⟩ := ih T ht hb
    exact ⟨H,hh.trans ht.1,crit⟩

theorem Critical.nonempty {w : Edge → ℕ} {F : Finset Edge} (h : Critical w F) :
    F.Nonempty := by
  by_contra! empty
  exact h.1 ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun x y _ _ _ _ he => by
    simp [empty] at he⟩

/-- The two arms of every forced triangle already lie in the remainder. -/
private theorem blocked {w : Edge → ℕ} {F : Finset Edge} {x y : Vtx}
    (bad : ¬ Fits w F) (b : Edge → ℕ) (paint : Paint w (↑F \ {s(x,y)}) b)
    (n : ℕ) (hn : n ≤ w s(x,y)) :
    ∃ z : Vtx, x ≠ z ∧ y ≠ z ∧ s(x,z) ∈ F ∧ s(y,z) ∈ F ∧
      b s(x,z) = n ∧ b s(y,z) = n := by
  classical
  let c (e : Edge) := if e = s(x,y) then n else b e
  have bound (e : Edge) (h : e ∈ F) : c e ≤ w e := by
    unfold c
    split
    · subst e
      exact hn
    · rename_i ne
      exact paint.1 e ⟨h,ne⟩
  have fail : ¬ Safe F c := fun h => bad ⟨c,bound,h⟩
  unfold Safe at fail
  push Not at fail
  obtain ⟨u,v,t,huv,hut,hvt,a,d,f,p,q,_⟩ := fail
  have key (i j k : Vtx) (hi : i ≠ k) (hj : j ≠ k) (e : s(i,j) = s(x,y))
      (l : s(i,k) ∈ F) (r : s(j,k) ∈ F) (hl : c s(i,j) = c s(i,k))
      (hr : c s(i,j) = c s(j,k)) :
      ∃ z : Vtx, x ≠ z ∧ y ≠ z ∧ s(x,z) ∈ F ∧ s(y,z) ∈ F ∧
        b s(x,z) = n ∧ b s(y,z) = n := by
    have h₁ : s(i,k) ≠ s(x,y) := by rw [← e]; simp [Ne.symm hj,Ne.symm hi]
    have h₂ : s(j,k) ≠ s(x,y) := by rw [← e]; simp [Ne.symm hj,Ne.symm hi]
    have bl : b s(i,k) = n := by simpa [c,e,h₁] using hl.symm
    have br : b s(j,k) = n := by simpa [c,e,h₂] using hr.symm
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨k,hi,hj,l,r,bl,br⟩
    · exact ⟨k,hj,hi,r,l,br,bl⟩
  by_cases e : s(u,v) = s(x,y)
  · exact key u v t hut hvt e d f p q
  by_cases e' : s(u,t) = s(x,y)
  · rw [Sym2.eq_swap (a := v) (b := t)] at f q
    exact key u t v huv hvt.symm e' a f p.symm (p.symm.trans q)
  by_cases e'' : s(v,t) = s(x,y)
  · rw [Sym2.eq_swap (a := u) (b := v)] at a q
    rw [Sym2.eq_swap (a := u) (b := t)] at d p
    exact key v t u huv.symm hut.symm e'' a d q.symm
      (by rw [Sym2.eq_swap (a := u) (b := v)] at p; exact q.symm.trans p)
  exact (paint.2 u v t huv hut hvt ⟨a,e⟩ ⟨d,e'⟩ ⟨f,e''⟩
    (by simpa [c,e,e'] using p) (by simpa [c,e,e''] using q)).elim

/-- One colouring of the remainder witnesses all blocked labels at once. -/
theorem Critical.fan {w : Edge → ℕ} {F : Finset Edge} (h : Critical w F)
    {x y : Vtx} (he : s(x,y) ∈ F) :
    ∃ b, Paint w (↑F \ {s(x,y)}) b ∧
      ∃ z : Fin (w s(x,y) + 1) ↪ Vtx, ∀ i, x ≠ z i ∧ y ≠ z i ∧
        s(x,z i) ∈ F ∧ s(y,z i) ∈ F ∧ b s(x,z i) = i.val ∧ b s(y,z i) = i.val := by
  classical
  obtain ⟨b,hb⟩ := h.2 _ (Finset.erase_ssubset he)
  rw [Finset.coe_erase] at hb
  choose z hz using fun i : Fin (w s(x,y) + 1) => blocked h.1 b hb i.val
    (Nat.le_of_lt_succ i.isLt)
  have inj : Function.Injective z := by
    intro i j eq
    have a := (hz i).2.2.2.2.1
    rw [eq] at a
    exact Fin.ext (a.symm.trans (hz j).2.2.2.2.1)
  exact ⟨b,hb,⟨z,inj⟩,hz⟩

/-- Forget the colours but retain all capacities and crossing edges. -/
def Web (w : Edge → ℕ) (F : Finset Edge) : Prop :=
  F.Nonempty ∧ ∀ x y : Vtx, s(x,y) ∈ F →
    ∃ z : Fin (w s(x,y) + 1) ↪ Vtx, ∀ i, x ≠ z i ∧ y ≠ z i ∧
      s(x,z i) ∈ F ∧ s(y,z i) ∈ F ∧ i.val ≤ w s(x,z i) ∧ i.val ≤ w s(y,z i)

theorem Critical.web {w : Edge → ℕ} {F : Finset Edge} (h : Critical w F) : Web w F := by
  refine ⟨h.nonempty,?_⟩
  intro x y he
  obtain ⟨b,hb,z,hz⟩ := h.fan he
  refine ⟨z,?_⟩
  intro i
  obtain ⟨hx,hy,a,d,p,q⟩ := hz i
  refine ⟨hx,hy,a,d,p.ge.trans (hb.1 _ ⟨a,?_⟩),q.ge.trans (hb.1 _ ⟨d,?_⟩)⟩
  · simp [Ne.symm hx,Ne.symm hy]
  · simp [Ne.symm hx,Ne.symm hy]

def Hits (g : Edge → ℕ) : Prop := ∀ A : Set Vtx, #A = ℵ_ (ω + 1) → ¬ ZeroOn g A

def Layer (g : Edge → ℕ) (n : ℕ) (D : Set Vtx) : Set Edge :=
  {e | g e = n+1 ∧ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∉ D}

/-- If every layer can be coloured after its own small deletion,
combine all countably many colourings on a single full set. -/
theorem assemble (g : Edge → ℕ) (hit : Hits g) (D : ℕ → Set Vtx)
    (small : ∀ n, #(D n) ≤ ℵ_ ω) (b : ℕ → Edge → ℕ)
    (safe : ∀ n, Safe (Layer g n (D n)) (b n)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  let S : Set Vtx := (⋃ n, D n)ᶜ
  have mu : ℵ₀ ≤ (ℵ_ ω : Cardinal.{0}) := aleph0_le_aleph _
  have big : #Vtx ≤ #S := by
    by_contra! lt
    have hs : #S ≤ ℵ_ ω :=
      Order.lt_succ_iff.mp (lt.trans_le (mk_Vtx.le.trans succ_aleph_omega.ge))
    have hu := mk_iUnion_le_mul D small
    rw [mk_nat] at hu
    have hd := hu.trans ((mul_le_mul' mu le_rfl).trans (mul_eq_self mu).le)
    have sub : (univ : Set Vtx) ⊆ S ∪ ⋃ n, D n := by
      intro x _
      exact or_iff_not_imp_right.mpr fun h => h
    have le := (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
      ((add_le_add hs hd).trans (add_eq_self mu).le))
    rw [mk_univ,mk_Vtx] at le
    exact (Order.lt_succ _).not_ge (succ_aleph_omega.le.trans le)
  obtain ⟨e⟩ := (Cardinal.le_def Vtx S).mp big
  let f (x : Vtx) := (e x).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have out (x : Vtx) (n : ℕ) : f x ∉ D n :=
    fun h => (e x).property (mem_iUnion.mpr ⟨n,h⟩)
  let E (k : ℕ) (p : Edge) := Sym2.map f p ∈ Layer g k.unpair.1 (D k.unpair.1) ∧
    b k.unpair.1 (Sym2.map f p) = k.unpair.2
  apply CoordinateCollision.negative_of_cover _ E
  · intro k x y z a d l r s t
    exact safe k.unpair.1 (f x) (f y) (f z) (inj.ne a) (inj.ne d) (inj.ne l)
      r.1 s.1 t.1 (r.2.trans s.2.symm) (r.2.trans t.2.symm)
  · intro A ha
    by_contra bad
    apply hit (f '' A) ((mk_image_eq inj).trans ha)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    by_contra hn
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have edge : s(f x,f y) ∈ Layer g n (D n) := by
      refine ⟨eq,fun h => ne (Sym2.mk_isDiag_iff.mp h),?_⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact out x n
      · exact out y n
    apply bad
    refine ⟨Nat.pair n (b n s(f x,f y)),x,hx,y,hy,fun h => ne (congrArg f h),?_⟩
    unfold E
    rw [Nat.unpair_pair]
    exact ⟨edge,rfl⟩

/-- The host colour is fixed *before* the deletion and the budget
function. All triangles in the obstruction use that one colour. -/
theorem forced_critical (g : Edge → ℕ) (hit : Hits g)
    (ram : CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0})) :
    ∃ n : ℕ, ∀ D : Set Vtx, #D ≤ ℵ_ ω → ∀ w : Edge → ℕ,
      ∃ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D ∧ Critical w F ∧ Web w F := by
  classical
  by_contra! avoid
  choose D small w no using avoid
  have fits (n : ℕ) : Fits (w n) (Layer g n (D n)) := by
    apply finite_to_global
    intro F sub
    by_contra bad
    obtain ⟨H,hh,crit⟩ := shrink _ _ bad
    exact no n H (fun _ h => sub (hh h)) crit crit.web
  unfold Fits at fits
  choose b hb using fits
  exact assemble g hit D small b (fun n => (hb n).2) ram

/-- The exact negative target with only finite *uncoloured* tests
remaining. Each arm must afford its position in the fan. -/
theorem negative_iff_web_free :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) ↔
      ∃ g : Edge → ℕ, Hits g ∧ ∀ n : ℕ, ∃ D : Set Vtx, #D ≤ ℵ_ ω ∧
        ∃ w : Edge → ℕ, ∀ F : Finset Edge, (F : Set Edge) ⊆ Layer g n D → ¬ Web w F := by
  constructor
  · intro hn
    unfold CardinalCountableColorRamsey at hn
    obtain ⟨g,hg⟩ := not_forall.mp hn
    refine ⟨g,fun A ha hz => hg (Or.inl ⟨A,hz,ha⟩),?_⟩
    intro n
    refine ⟨∅,by simp,fun _ => 0,?_⟩
    intro F sub web
    obtain ⟨e,he⟩ := web.1
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨z,hz⟩ := web.2 x y he
      obtain ⟨hx,hy,a,d,_,_⟩ := hz 0
      have edge := sub he
      exact hg (Or.inr ⟨n,x,y,z 0,fun h => edge.2.1 (Sym2.mk_isDiag_iff.mpr h),hx,hy,
        edge.1,(sub a).1,(sub d).1⟩)
  · rintro ⟨g,hit,avoid⟩ ram
    obtain ⟨n,force⟩ := forced_critical g hit ram
    obtain ⟨D,small,w,no⟩ := avoid n
    obtain ⟨F,sub,_,web⟩ := force D small w
    exact no F sub web

end Erdos1168.EdgeBudgets

#print axioms Erdos1168.EdgeBudgets.finite_to_global
#print axioms Erdos1168.EdgeBudgets.Critical.fan
#print axioms Erdos1168.EdgeBudgets.forced_critical
#print axioms Erdos1168.EdgeBudgets.negative_iff_web_free
