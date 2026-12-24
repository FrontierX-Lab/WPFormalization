import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedGrouping
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOrderedCoefficients

/-! Expand a full ordered presentation into the degrees, genera and
explicit cusp-label allocations counted in (R.5)–(R.6). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.RandomGeometry

variable {g n r l v w : ℕ}

/-- All allocation degrees on the three types of complement branches. -/
def orderedBranchDegree (p : Fin w → ℕ) : OrderedPenaltyBranches l v w → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) p)

theorem ordered_branch_degree_sum (p : Fin w → ℕ) :
    (∑ b : OrderedPenaltyBranches l v w, orderedBranchDegree p b) = l+2*v+∑ i,p i := by
  simp [orderedBranchDegree,Fintype.sum_sum_type,mul_comm,add_assoc]

/-- The same complete presentation with the actual branch degree vector
made explicit. A cuff allocation retains every individual edge label. -/
def OrderedRootedAllocations (g n r l v w : ℕ) :=
  Σ _q : Fin w → Fin (g+1), Σ p : Fin w → Fin (r+1),
    (Fin n → Fin ((l+v)+w+1)) × CuffAssignments r (orderedBranchDegree (l:=l) (v:=v) fun i => (p i).val)

instance : Fintype (OrderedRootedAllocations g n r l v w) := by
  unfold OrderedRootedAllocations CuffAssignments
  infer_instance

namespace OrderedRootedAllocations

def catalogue (A : OrderedRootedAllocations g n r l v w) :
    OrderedRootedCatalogue g n r l v w :=
  ⟨A.1,A.2.2.1,A.2.2.2.val⟩

theorem catalogue_injective :
    Function.Injective (catalogue : OrderedRootedAllocations g n r l v w → _) := by
  rintro ⟨q,p,σ,f⟩ ⟨q',p',σ',f'⟩ h
  have hq := congrArg OrderedRootedCatalogue.genera h
  have hσ := congrArg OrderedRootedCatalogue.cusps h
  have hf := congrArg OrderedRootedCatalogue.cuffs h
  change q=q' at hq
  change σ=σ' at hσ
  change f.val=f'.val at hf
  subst q'
  subst σ'
  have hp : p=p' := by
    funext i
    apply Fin.ext
    have h₁ := f.property (Sum.inr (Sum.inr i))
    have h₂ := f'.property (Sum.inr (Sum.inr i))
    rw [hf] at h₁
    exact h₁.symm.trans h₂
  subst p'
  obtain rfl : f=f' := Subtype.ext hf
  rfl

private theorem vertex_one (i : Fin l) :
    orderedPenaltyVertexFin l v w (some (Sum.inl i)) =
      (Fin.castAdd w (Fin.castAdd v i)).succ := rfl

private theorem vertex_two (i : Fin v) :
    orderedPenaltyVertexFin l v w (some (Sum.inr (Sum.inl i))) =
      (Fin.castAdd w (Fin.natAdd l i)).succ := rfl

private theorem vertex_other (i : Fin w) :
    orderedPenaltyVertexFin l v w (some (Sum.inr (Sum.inr i))) =
      (Fin.natAdd (l+v) i).succ := rfl

theorem catalogue_genus_eq (A : OrderedRootedAllocations g n r l v w) (h : ℕ) :
    (A.catalogue.cutData h).genus = orderedPenaltyGenus h l v w (fun i => (A.1 i).val) := by
  funext j
  obtain ⟨b,rfl⟩ := (orderedPenaltyVertexFin l v w).surjective j
  cases b with
  | none => simp [OrderedRootedCatalogue.cutData,CutSkeleton.cutData,orderedPenaltyGenus]
  | some b =>
    rcases b with i|i
    · change OrderedRootedCatalogue.genusAt (l:=l) (v:=v) h _ _ = _
      rw [OrderedRootedCatalogue.genusAt_branch_one,vertex_one,orderedPenaltyGenus,Fin.cons_succ,
        Fin.append_left,Fin.append_left]
    · rcases i with i|i
      · change OrderedRootedCatalogue.genusAt (l:=l) (v:=v) h _ _ = _
        rw [OrderedRootedCatalogue.genusAt_branch_two,vertex_two,orderedPenaltyGenus,Fin.cons_succ,
          Fin.append_left,Fin.append_right]
      · change OrderedRootedCatalogue.genusAt (l:=l) (v:=v) h _ _ = _
        rw [OrderedRootedCatalogue.genusAt_branch_other,vertex_other,orderedPenaltyGenus,Fin.cons_succ,
          Fin.append_right]
        rfl

theorem catalogue_branch_degree (A : OrderedRootedAllocations g n r l v w) (h : ℕ)
    (b : OrderedPenaltyBranches l v w) :
    CutGraphData.degree (A.catalogue.cutData h) (orderedPenaltyVertexFin l v w (some b)) =
      orderedBranchDegree (fun j => (A.2.1 j).val) b := by
  let E := A.catalogue.cutData h
  let f := A.2.2.2
  have he (e : Fin r) (j : Fin 2) :
      E.edgeVertex (e,j)=orderedPenaltyVertexFin l v w (some b) ↔ j=1 ∧ f.val e=b := by
    fin_cases j
    · change 0 = orderedPenaltyVertexFin l v w (some b) ↔ (0:Fin 2)=1 ∧ _
      simp only [ordered_penalty_vertex_branch,show (0 : Fin 2) ≠ 1 by decide,false_and,iff_false]
      exact (Fin.succ_ne_zero _).symm
    · change orderedPenaltyVertexFin l v w (some (f.val e)) =
        orderedPenaltyVertexFin l v w (some b) ↔ (1:Fin 2)=1 ∧ _
      simp
  let ef : {e : Fin r // f.val e=b} ≃
      {s : Fin r × Fin 2 // E.edgeVertex s=orderedPenaltyVertexFin l v w (some b)} :=
    { toFun := fun e => ⟨(e.val,1),(he e.val 1).mpr ⟨rfl,e.property⟩⟩
      invFun := fun s => ⟨s.val.1,((he s.val.1 s.val.2).mp s.property).2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun s => Subtype.ext (Prod.ext rfl (((he s.val.1 s.val.2).mp s.property).1.symm)) }
  change Fintype.card {s : Fin r × Fin 2 // E.edgeVertex s =
    orderedPenaltyVertexFin l v w (some b)} = _
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.card_congr ef).symm.trans (f.property b)

theorem catalogue_degree_sum (A : OrderedRootedAllocations g n r l v w) :
    l+2*v+∑ i,(A.2.1 i).val = r := by
  let f := A.2.2.2
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f.val)
  rw [Fintype.card_sigma,Fintype.card_fin] at hh
  have he (b : OrderedPenaltyBranches l v w) :
      Fintype.card {e : Fin r // f.val e=b} = orderedBranchDegree (fun j => (A.2.1 j).val) b := by
    rw [←Nat.card_eq_fintype_card]
    exact f.property b
  simp only [he,ordered_branch_degree_sum] at hh
  exact hh

theorem catalogue_degree_eq (A : OrderedRootedAllocations g n r l v w) (h : ℕ) :
    CutGraphData.degree (A.catalogue.cutData h) = orderedPenaltyDegree l v w (fun i => (A.2.1 i).val) := by
  funext j
  obtain ⟨b,rfl⟩ := (orderedPenaltyVertexFin l v w).surjective j
  cases b with
  | none =>
    rw [ordered_penalty_vertex_root,degree_of_one_incidence _ _ (A.catalogue.cutData_root h)]
    exact A.catalogue_degree_sum.symm
  | some b =>
    rw [A.catalogue_branch_degree h b]
    rcases b with i|i
    · rw [vertex_one,orderedPenaltyDegree,Fin.cons_succ,Fin.append_left,Fin.append_left]
      rfl
    · rcases i with i|i
      · rw [vertex_two,orderedPenaltyDegree,Fin.cons_succ,Fin.append_left,Fin.append_right]
        rfl
      · rw [vertex_other,orderedPenaltyDegree,Fin.cons_succ,Fin.append_right]
        rfl

theorem catalogue_boundary_eq (A : OrderedRootedAllocations g n r l v w) (h : ℕ)
    (i : Fin ((l+v)+w+1)) :
    (A.catalogue.cutData h).boundaryCount i =
      orderedPenaltyDegree l v w (fun j => (A.2.1 j).val) i + cutCuspHistogram A.2.2.1 i := by
  have hc := CutSkeleton.boundaryCount_cuspHistogram (orderedPenaltySkeleton A.catalogue.cuffs)
    (OrderedRootedCatalogue.genusAt h (fun j => (A.1 j).val)) A.2.2.1 i
  change (A.catalogue.cutData h).boundaryCount i =
    cutCuspHistogram A.2.2.1 i + CutGraphData.degree (A.catalogue.cutData h) i at hc
  rw [hc,A.catalogue_degree_eq,add_comm]

/-- The individual cusp histogram on the common ordered vertex set. -/
def histogram (A : OrderedRootedAllocations g n r l v w) : Fin ((l+v)+w+1) →₀ ℕ :=
  cutCuspHistogram A.2.2.1

/-- The actual sector cutoffs to be retained when the finite catalogue
sum is converted into the coefficient expression. -/
def Allowed (A : OrderedRootedAllocations g n r l v w) (h : ℕ) (θ : ℝ) : Prop :=
  (∀ i, 1 ≤ (A.2.1 i).val ∧ 1 ≤ complexity (A.1 i).val (A.2.1 i).val) ∧
  g+l+v+w = h+(∑ i,(A.1 i).val)+r ∧
  A.histogram 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
  ∀ j : Fin ((l+v)+w+1), Stable (orderedPenaltyGenus h l v w (fun i => (A.1 i).val) j)
    (orderedPenaltyDegree l v w (fun i => (A.2.1 i).val) j + A.histogram j)

/-- The nonexceptional complement has positive reduced complexity and
the same Euler and total cuff count as the original cut. -/
def AllowedShape (g r h l v w : ℕ) (p q : Fin w → ℕ) : Prop :=
  (∀ i, 1 ≤ p i ∧ 1 ≤ complexity (q i) (p i)) ∧
  g+l+v+w = h+(∑ i,q i)+r ∧ l+2*v+∑ i,p i=r

theorem allowed_iff (A : OrderedRootedAllocations g n r l v w) (h : ℕ) (θ : ℝ) :
    A.Allowed h θ ↔
      AllowedShape g r h l v w (fun i => (A.2.1 i).val) (fun i => (A.1 i).val) ∧
      A.histogram 0 ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
      ∀ j : Fin ((l+v)+w+1), Stable (orderedPenaltyGenus h l v w (fun i => (A.1 i).val) j)
        (orderedPenaltyDegree l v w (fun i => (A.2.1 i).val) j + A.histogram j) := by
  constructor
  · intro ha
    exact ⟨⟨ha.1,ha.2.1,A.catalogue_degree_sum⟩,ha.2.2⟩
  · intro ha
    exact ⟨ha.1.1,ha.1.2.1,ha.2⟩

theorem catalogue_boundary_pos (A : OrderedRootedAllocations g n r l v w) (h : ℕ)
    (hr : 1 ≤ r) (hP : ∀ j, 1 ≤ (A.2.1 j).val) (b : Fin ((l+v)+w+1)) :
    1 ≤ (A.catalogue.cutData h).boundaryCount b := by
  rw [A.catalogue_boundary_eq h b]
  apply le_trans _ (Nat.le_add_right _ _)
  rw [← A.catalogue_degree_eq]
  obtain ⟨j,rfl⟩ := (orderedPenaltyVertexFin l v w).surjective b
  cases j with
  | none =>
    rw [ordered_penalty_vertex_root, degree_of_one_incidence _ _ (A.catalogue.cutData_root h)]
    exact hr
  | some j =>
    rw [A.catalogue_branch_degree h j]
    rcases j with _|j
    · exact le_rfl
    · rcases j with _|j
      · exact (by decide : 1 ≤ (2:ℕ))
      · exact hP j

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {h : ℕ} {θ : ℝ} (hr : 1 ≤ r)
  (t : ActualPenaltyPresentations T g n r h l v w θ)

private theorem ofActual_degree_le (b : OrderedPenaltyBranches l v w) :
    CutGraphData.degree (T.cut t.1) (orderedPenaltyBranchVertex (T.cut t.1) t.2.1 t.2.2 b).val ≤ r := by
  rw [← ordered_penalty_cuff_fiber_card]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (Nat.card_fin _)

/-- Recover the original allocation vector from every actual rooted
presentation. The multiplicities are the literal distinct physical
cuffs attached to each branch. -/
def ofActual : OrderedRootedAllocations g n r l v w := by
  let D := T.cut t.1
  let c := t.2.1
  let s := t.2.2
  let A := actualPenaltyPresentationCode T hr t
  let pv (i : Fin w) : Fin (r+1) :=
    ⟨CutGraphData.degree D (orderedPenaltyBranchVertex D c s (Sum.inr (Sum.inr i))).val,
      Nat.lt_succ_of_le (ofActual_degree_le T t _)⟩
  refine ⟨A.genera,pv,A.cusps,⟨A.cuffs,?_⟩⟩
  intro b
  change Nat.card {i : Fin r // orderedPenaltyEdgeAssignment D c s i=b} =
    orderedBranchDegree (fun i => (pv i).val) b
  rw [ordered_penalty_cuff_fiber_card D c s b]
  rcases b with i|i
  · exact (Finset.mem_filter.mp (ordered_penalty_branch_one D c s i)).2.2
  · rcases i with i|i
    · exact (Finset.mem_filter.mp (ordered_penalty_branch_two D c s i)).2.2
    · rfl

@[simp] theorem ofActual_catalogue : (ofActual T hr t).catalogue = actualPenaltyPresentationCode T hr t := rfl

theorem ofActual_allowed : (ofActual T hr t).Allowed h θ := by
  let D := T.cut t.1
  let c := t.2.1
  let s := t.2.2
  let A := ofActual T hr t
  let I : D.Isomorphism (A.catalogue.cutData h) :=
    OrderedRootedCatalogue.ofActualIsomorphism D c s hr (T.cut_connected t.1) (T.cut_euler t.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    let b := (orderedPenaltyBranchVertex D c s (Sum.inr (Sum.inr j))).val
    have hb := ordered_penalty_branch_positive D c s j
    have hp := CutGraphData.degree_pos D hr (T.cut_connected t.1) b
    have hc := (actual_complement_euler T t.1 c.val hr c.property.2.2.1).2.2.2.2.1 b hb
    change (1:ℤ) ≤ 2*(D.genus b:ℤ)-2+CutGraphData.degree D b at hc
    change 1 ≤ CutGraphData.degree D b ∧ 1 ≤ complexity (D.genus b) (CutGraphData.degree D b)
    exact ⟨hp,by unfold complexity;omega⟩
  · have he := Fintype.sum_equiv I.vertexEquiv D.genus
      (A.catalogue.cutData h).genus (fun j => (I.genus_eq j).symm)
    have ec := T.cut_euler t.1
    change (∑ j : Fin D.components,D.genus j)+r+1=g+D.components at ec
    rw [he, A.catalogue_genus_eq] at ec
    change (∑ j : Fin ((l+v)+w+1), orderedPenaltyGenus h l v w (fun i => (A.1 i).val) j)+r+1 =
      g+D.components at ec
    simp [orderedPenaltyGenus,Fin.sum_univ_succ,Fin.sum_univ_add] at ec
    have hC : D.components = (l+v)+w+1 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (orderedPenaltyVertices D c s)
    change g+l+v+w = h+(∑ i,(A.1 i).val)+r
    omega
  · have hc : A.histogram 0 = (D.cuspSet {c.val}).card := by
      unfold histogram
      rw [cutCuspHistogram_eq_card, Fintype.card_subtype]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,MulticurveCutData.cuspSet,Finset.mem_singleton]
      change orderedPenaltyVertices D c s (D.cuspVertex j)=0 ↔ D.cuspVertex j=c.val
      rw [← ordered_penalty_vertices_root D c s,(orderedPenaltyVertices D c s).injective.eq_iff]
    exact hc ▸ c.property.2.1
  · intro j
    change Stable (orderedPenaltyGenus h l v w (fun i => (A.1 i).val) j)
      (orderedPenaltyDegree l v w (fun i => (A.2.1 i).val) j+cutCuspHistogram A.2.2.1 j)
    rw [← A.catalogue_boundary_eq h j,← A.catalogue_genus_eq h]
    obtain ⟨b,rfl⟩ := I.vertexEquiv.surjective j
    rw [I.genus_eq,← I.boundaryCount_eq]
    exact T.cut_stable t.1 b

end OrderedRootedAllocations
end WP.V5.DenseGeometry
