import Papers.WP.Proof.Topology.FiniteGraphFundamentalGroup

/-! The genuine finite graph generators can omit a prescribed
non-loop edge by choosing its two actual endpoint paths compatibly. -/

noncomputable section
open Set Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

variable {x : X} (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
  (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))

private def routedSpoke {y : X} (r : PointRoute y) : Path x y :=
  (P r.vertexOf).trans r.leg

private theorem routedSpoke_star {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) :
    routedSpoke P r = (P v).trans (r.starLeg v hy) := by
  have he := r.vertexOf_eq_of_mem_star v hy
  subst v
  rfl

private def compatibleSpokes (y : X) : Path x y := routedSpoke P (chosenRoute hhigh y)

private theorem compatibleSpokes_close_star [CWComplex.Finite (univ : Set X)]
    (v : Vertex (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ vertexStar v) :
    LocalPathGeneration.closeClass (compatibleSpokes P hhigh) (Path.Homotopic.Quotient.mk γ) = 1 := by
  let : ContractibleSpace (vertexStar v) := contractible_vertexStar hhigh v
  have ha : a ∈ vertexStar v := hγ ⟨0,γ.source⟩
  have hb : b ∈ vertexStar v := hγ ⟨1,γ.target⟩
  let ra := chosenRoute hhigh a
  let rb := chosenRoute hhigh b
  let α := ra.starLeg v ha
  let β := rb.starLeg v hb
  have hα := ra.starLeg_range_subset v ha
  have hβ := rb.starLeg_range_subset v hb
  have he : (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk β := Path.Homotopic.Quotient.eq.mpr
    (SubsetPathHomotopy.homotopic_of_range_subset (α.trans γ) β (range_trans_subset α γ hα hγ) hβ)
  unfold LocalPathGeneration.closeClass compatibleSpokes
  rw [routedSpoke_star P ra v ha,routedSpoke_star P rb v hb]
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk α) (Path.Homotopic.Quotient.mk γ),he,
    ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]
  rfl

private def edgeLoopFrom (e : Edge (X := X)) (b c : Bool) : FundamentalGroup X x :=
  Path.Homotopic.Quotient.mk ((P (armVertex e b)).trans
    ((edgeConnector e b c).trans (P (armVertex e c)).symm))

private def endpointPathFrom (e : Edge (X := X)) (b : Bool) : Path x (edgePath e (armParameter b 0)) :=
  (P (armVertex e b)).cast rfl (armMap_zero e b)

private theorem routedSpoke_arm (e : Edge (X := X)) (b : Bool) (t : unitInterval) :
    routedSpoke P (PointRoute.arm e b t rfl) =
      (endpointPathFrom P e b).trans ((edgePath e).subpath (armParameter b 0) (armParameter b t)) := by
  change (P (armVertex e b)).trans (armPrefix e b t) = _
  rw [armPrefix_eq_subpath]
  rfl

private theorem edgeLoopFrom_raw (e : Edge (X := X)) (b c : Bool) :
    edgeLoopFrom P e b c =
      (Path.Homotopic.Quotient.mk (endpointPathFrom P e b)).trans
        ((Path.Homotopic.Quotient.mk ((edgePath e).subpath (armParameter b 0) (armParameter c 0))).trans
          (Path.Homotopic.Quotient.mk (endpointPathFrom P e c)).symm) := by
  apply congrArg Path.Homotopic.Quotient.mk
  ext s
  simp only [Path.trans_apply,endpointPathFrom,edgeConnector]
  split_ifs <;> rfl

private theorem compatibleSpokes_close_edge
    (e : Edge (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ openCell 1 e) :
    ∃ i j : Bool,
      LocalPathGeneration.closeClass (compatibleSpokes P hhigh) (Path.Homotopic.Quotient.mk γ) =
        edgeLoopFrom P e i j := by
  have ha : a ∈ openCell 1 e := hγ ⟨0,γ.source⟩
  have hb : b ∈ openCell 1 e := hγ ⟨1,γ.target⟩
  obtain ⟨i,s,hs,hr,hpos⟩ := (chosenRoute hhigh a).eq_arm_of_mem_openEdge e ha
  obtain ⟨j,t,ht,hr',hpos'⟩ := (chosenRoute hhigh b).eq_arm_of_mem_openEdge e hb
  subst a
  subst b
  refine ⟨i,j,?_⟩
  have hhom := path_homotopic_edge_subpath hhigh e (armParameter i s) (armParameter j t)
    (armParameter_mem_Ioo_of_pos i s hpos) (armParameter_mem_Ioo_of_pos j t hpos') γ hγ
  unfold LocalPathGeneration.closeClass compatibleSpokes
  erw [hr,hr',routedSpoke_arm,routedSpoke_arm,Path.Homotopic.Quotient.eq.mpr hhom,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,edgeLoopFrom_raw]
  exact PathClassAlgebra.close_subpaths (edgePath e) (armParameter i 0) (armParameter j 0)
    (armParameter i s) (armParameter j t) _ _

private theorem edgeLoopFrom_same (e : Edge (X := X)) (b : Bool) : edgeLoopFrom P e b b = 1 := by
  unfold edgeLoopFrom
  rw [edgeConnector_same]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]
  rfl

private theorem edgeLoopFrom_reverse (e : Edge (X := X)) :
    edgeLoopFrom P e true false = (edgeLoopFrom P e false true)⁻¹ := by
  unfold edgeLoopFrom
  rw [edgeConnector_reverse,edgeConnector_forward]
  change (Path.Homotopic.Quotient.mk (P (rightVertex e))).trans
    ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).symm.trans
      (Path.Homotopic.Quotient.mk (P (leftVertex e))).symm) =
    ((Path.Homotopic.Quotient.mk (P (leftVertex e))).trans
      ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).trans
        (Path.Homotopic.Quotient.mk (P (rightVertex e))).symm)).symm
  rw [PathClassAlgebra.symm_trans_eq,PathClassAlgebra.symm_trans_eq]
  simp only [← Path.Homotopic.Quotient.mk_symm,Path.symm_symm,Path.Homotopic.Quotient.trans_assoc]

include hhigh in
/-- A prescribed actual edge with different endpoints can be omitted from
the finite set of generators, with an arbitrary original basepoint. -/
theorem generators_omit_nonloop_edge [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X]
    (e₀ : Edge (X := X)) (hne : leftVertex e₀ ≠ rightVertex e₀) :
    ∃ t : Finset (FundamentalGroup X x),
      Subgroup.closure (t : Set (FundamentalGroup X x)) = ⊤ ∧
      t.card + 1 ≤ Nat.card (cell (univ : Set X) 1) := by
  classical
  let : _root_.Finite (Edge (X := X)) := CWComplex.FiniteType.finite_cell 1
  let : Fintype (Edge (X := X)) := Fintype.ofFinite _
  let L (v : Vertex (X := X)) : Path x (vertexPoint v) :=
    if hv : v = rightVertex e₀ then
      ((vertexPath x (leftVertex e₀)).trans (orientedEdgePath e₀)).cast rfl (congrArg vertexPoint hv)
    else vertexPath x v
  have hL : L (leftVertex e₀) = vertexPath x (leftVertex e₀) := dite_eq_right hne
  have hR : L (rightVertex e₀) = (vertexPath x (leftVertex e₀)).trans (orientedEdgePath e₀) := by
    simp only [L,dite_eq_left rfl,Path.cast_rfl_rfl]
  let J := (Finset.univ : Finset (Edge (X := X))).erase e₀
  let t := J.image (fun e => edgeLoopFrom L e false true)
  have hZero : edgeLoopFrom L e₀ false true = 1 := by
    unfold edgeLoopFrom
    rw [edgeConnector_forward]
    change Path.Homotopic.Quotient.mk ((L (leftVertex e₀)).trans
      ((orientedEdgePath e₀).trans (L (rightVertex e₀)).symm)) = _
    rw [hL,hR,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]
    rfl
  have hEdge (e : Edge (X := X)) :
      edgeLoopFrom L e false true ∈ Subgroup.closure (t : Set (FundamentalGroup X x)) := by
    by_cases he : e = e₀
    · rw [he,hZero]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_image.mpr
        ⟨e,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,rfl⟩)
  refine ⟨t,?_,?_⟩
  · apply LocalPathGeneration.subgroup_eq_top_of_open_cover graphCover
      (graphCover_isOpen hhigh) (graphCover_covers hhigh) (compatibleSpokes L hhigh)
    intro i a b γ hγ
    cases i with
    | inl v =>
      rw [compatibleSpokes_close_star L hhigh v γ hγ]
      exact Subgroup.one_mem _
    | inr e =>
      obtain ⟨s,r,hr⟩ := compatibleSpokes_close_edge L hhigh e γ hγ
      rw [hr]
      cases s <;> cases r
      · rw [edgeLoopFrom_same]; exact Subgroup.one_mem _
      · exact hEdge e
      · rw [edgeLoopFrom_reverse]; exact Subgroup.inv_mem _ (hEdge e)
      · rw [edgeLoopFrom_same]; exact Subgroup.one_mem _
  · have hJ : J.card + 1 = Nat.card (cell (univ : Set X) 1) := by
      dsimp only [J]
      rw [Finset.card_erase_add_one (Finset.mem_univ e₀),Finset.card_univ,Nat.card_eq_fintype_card]
    exact (Nat.add_le_add_right Finset.card_image_le 1).trans_eq hJ

end WP.Topology.FiniteGraphPI1
