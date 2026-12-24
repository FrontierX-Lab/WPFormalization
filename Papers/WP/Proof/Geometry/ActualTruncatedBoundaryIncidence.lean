import Papers.WP.Proof.Geometry.ActualRetainedSideSegments

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Geometry.FiniteHalfspaces WP.Geometry.EuclideanConvexFan WP.Geometry.PlanarFaces

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))

/-- A finite original corner is a shared ACTUAL endpoint of the two retained side arcs;
no constant corner arc is inserted. The original closing permutation is retained. -/
theorem finite_corner_retained_endpoints
    (k : Fin (dirichletVertices Γ o F).card) (hk : ‖orderedDirichletVertex Γ o F hD k‖ < 1) :
    retainedSideFinishPoint Γ o F hD P q δ hq hδ hf
      ((finRotate (dirichletVertices Γ o F).card).symm k) =
        retainedSideStartPoint Γ o F hD P q δ hq hδ hf k := by
  apply klein_injective
  rw [klein_retainedSideFinishPoint, klein_retainedSideStartPoint]
  simp only [retainedSideFinish, Equiv.apply_symm_apply, retainedSideStart, dite_eq_right hk.ne]

/-- At an ideal corner the previous side ends exactly at the RIGHT/previous cut,
which is t0 of the true positively oriented horocycle arc. -/
theorem ideal_corner_previous_endpoint (i : ActualIdealIndex Γ o F hD) :
    retainedSideFinishPoint Γ o F hD P q δ hq hδ hf
      ((finRotate (dirichletVertices Γ o F).card).symm i) =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) 0 := by
  apply klein_injective
  rw [klein_retainedSideFinishPoint, framedHorocycleArc_zero]
  simp only [retainedSideFinish, Equiv.apply_symm_apply, dite_eq_left i.property]

/-- The next side starts at the LEFT/next cut, t1 of that same true horocycle arc. -/
theorem ideal_corner_next_endpoint (i : ActualIdealIndex Γ o F hD) :
    retainedSideStartPoint Γ o F hD P q δ hq hδ hf i =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) 1 := by
  apply klein_injective
  rw [klein_retainedSideStartPoint, framedHorocycleArc_one]
  simp only [retainedSideStart, dite_eq_left i.property]

include hdisj in
/-- Different actual ideal-corner cut arcs are disjoint, even if the corners project
to the same cusp class or ideal cycle. -/
theorem pairwise_disjoint_horocycle_cut_arcs :
    Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
      (range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))))
      (range (framedHorocycleArc (P k) (actualHorocycleHeight (q k) δ)
        (actualHorocycleHeight_pos (q k) δ (hq k) hδ)
        (idealCornerLeft Γ o F hD k (P k)) (idealCornerRight Γ o F hD k (P k))))) := by
  intro i k hik
  apply disjoint_left.mpr
  intro z hzi hzk
  exact disjoint_left.mp (hdisj hik)
    (framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨z, hzi, rfl⟩)
    (framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨z, hzk, rfl⟩)

include havoid in
/-- An actual cut arc meets no nonincident ORIGINAL retained side. -/
theorem cut_arc_disjoint_nonincident_retained_side (i : ActualIdealIndex Γ o F hD)
    (j : Fin (dirichletVertices Γ o F).card) (hj : j ≠ i.val)
    (hk : finRotate (dirichletVertices Γ o F).card j ≠ i.val) :
    Disjoint (range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))))
      (actualRetainedSide Γ o F hD δ j) := by
  apply disjoint_left.mpr
  intro z hzA hzS
  exact disjoint_left.mp (havoid i)
    (framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨z, hzA, rfl⟩)
    (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hk⟩, hzS.1⟩))

include hf hpole hhigh in
/-- A true cut arc can meet any retained side ONLY at its two true endpoints:
nonendpoint cut points lie in original D interior, while all original sides lie on its frontier. -/
theorem cut_arc_meets_retained_side_only_endpoints (i : ActualIdealIndex Γ o F hD)
    (j : Fin (dirichletVertices Γ o F).card) (t : I)
    (hz : framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) t ∈
        actualRetainedSide Γ o F hD δ j) : t = 0 ∨ t = 1 := by
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · exact Or.inr ht1
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  have hi := actual_horocycle_cut_arc_interior Γ hf o F hD i (P i) (hpole i)
    (actualHorocycleHeight (q i) δ) (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
    (hhigh i) t h0 h1
  have hfront : framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i)) t ∈
      frontier (dirichletCell Γ o) := by
    rw [frontier_dirichletCell_eq_cyclic_preimages Γ hf o F hD]
    exact mem_iUnion.mpr ⟨j, hz.1⟩
  exact ((mem_frontier_iff_notMem_interior hz.2.1).mp hfront hi).elim

include hf in
/-- Distinct ORIGINAL entire cyclic sides can intersect only in their original
endpoints. The contact-face proof uses the original full PF and actual F constraints. -/
theorem distinct_cyclic_side_inter_endpoint
    (i j : Fin (dirichletVertices Γ o F).card) (hij : i ≠ j) (w : ℂ)
    (hi : w ∈ actualCyclicEdge Γ o F hD i) (hj : w ∈ actualCyclicEdge Γ o F hD j) :
    w = orderedDirichletVertex Γ o F hD i ∨
      w = orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) := by
  classical
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  by_contra hn
  push Not at hn
  have hwopen : w ∈ openSegment ℝ (p i) (p (next i)) :=
    mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm hi
  obtain ⟨a, _, hcontact⟩ := cyclic_edge_eq_original_contact Γ hf o F hD j
  let f : F → ℂ →ᴬ[ℝ] ℝ := fun b => kleinComparisonAffine o ((b : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  have hface : affineContact f a = actualCyclicEdge Γ o F hD j := by
    change affineContact f a = segment ℝ _ _
    rw [← hcontact]
    ext x
    simp only [affineContact, heq, f, kleinComparisonAffine_apply]
  have hpI := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hpN := orderedDirichletVertex_mem_extremePoints Γ o F hD (next i)
  have hpJ := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  have hpJN := orderedDirichletVertex_mem_extremePoints Γ o F hD (next j)
  have haR : p i ∈ affineRegion f := heq ▸ hpI.1
  have hbR : p (next i) ∈ affineRegion f := heq ▸ hpN.1
  have hwF : w ∈ affineContact f a := hface ▸ hj
  have hA := (isExtreme_affineContact f a).left_mem_of_mem_openSegment haR hbR hwF hwopen
  have hB := (isExtreme_affineContact f a).right_mem_of_mem_openSegment haR hbR hwF hwopen
  rw [hface] at hA hB
  have hAe := (mem_extremePoints_iff_forall_segment.mp hpI).2 _ hpJ.1 _ hpJN.1 hA
  have hBe := (mem_extremePoints_iff_forall_segment.mp hpN).2 _ hpJ.1 _ hpJN.1 hB
  have hab : p i ≠ p (next i) := orderedDirichletVertex_adjacent_ne Γ hf o F hD i
  have he : actualCyclicEdge Γ o F hD i = actualCyclicEdge Γ o F hD j := by
    change segment ℝ (p i) (p (next i)) = segment ℝ (p j) (p (next j))
    dsimp only [p]
    rcases hAe with hA | hA <;> rcases hBe with hB | hB
    · exact (hab (hA.symm.trans hB)).elim
    · rw [hA, hB]
    · rw [hA, hB, segment_symm]
    · exact (hab (hA.symm.trans hB)).elim
  exact hij (actualCyclicEdge_injective Γ hf o F hD he)

include hf in
/-- Nonadjacent actual retained sides are disjoint. This is an actual intersection
statement, not a consequence inferred merely from their compactness. -/
theorem retained_sides_disjoint_of_no_shared_vertex
    (i j : Fin (dirichletVertices Γ o F).card) (hij : i ≠ j)
    (h0 : i ≠ finRotate (dirichletVertices Γ o F).card j)
    (h1 : finRotate (dirichletVertices Γ o F).card i ≠ j)
    (h2 : finRotate (dirichletVertices Γ o F).card i ≠
      finRotate (dirichletVertices Γ o F).card j) :
    Disjoint (actualRetainedSide Γ o F hD δ i) (actualRetainedSide Γ o F hD δ j) := by
  apply disjoint_left.mpr
  intro z hzi hzj
  have hI := distinct_cyclic_side_inter_endpoint Γ o F hD hf i j hij (klein z) hzi.1 hzj.1
  have hJ := distinct_cyclic_side_inter_endpoint Γ o F hD hf j i hij.symm (klein z) hzj.1 hzi.1
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ
  · exact hij (orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ))
  · exact h0 (orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ))
  · exact h1 (orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ))
  · exact h2 (orderedDirichletVertex_injective Γ o F hD (hI.symm.trans hJ))

include hf in
/-- A point of the OPEN original side belongs to no different original side. -/
theorem open_cyclic_side_avoids_other_side
    (i j : Fin (dirichletVertices Γ o F).card) (hij : i ≠ j) (w : ℂ)
    (hi : w ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
    (hj : w ∈ actualCyclicEdge Γ o F hD j) : False := by
  have he := distinct_cyclic_side_inter_endpoint Γ o F hD hf i j hij w
    (openSegment_subset_segment _ _ _ hi) hj
  rcases he with he | he
  · rw [he] at hi
    exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i (left_mem_openSegment_iff.mp hi)
  · rw [he] at hi
    exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i (right_mem_openSegment_iff.mp hi)

include hf in
/-- Two adjacent retained sides can meet only at their ORIGINAL shared corner. -/
theorem adjacent_retained_sides_klein_corner (k : Fin (dirichletVertices Γ o F).card)
    (z : ℍ) (hzP : z ∈ actualRetainedSide Γ o F hD δ
      ((finRotate (dirichletVertices Γ o F).card).symm k))
    (hzK : z ∈ actualRetainedSide Γ o F hD δ k) :
    klein z = orderedDirichletVertex Γ o F hD k := by
  let next := finRotate (dirichletVertices Γ o F).card
  have hidx := actual_vertex_neighbor_indices_distinct Γ hf o F hD k
  have hP := distinct_cyclic_side_inter_endpoint Γ o F hD hf (next.symm k) k hidx.1
    (klein z) hzP.1 hzK.1
  have hK := distinct_cyclic_side_inter_endpoint Γ o F hD hf k (next.symm k) hidx.1.symm
    (klein z) hzK.1 hzP.1
  change klein z = orderedDirichletVertex Γ o F hD (next.symm k) ∨
    klein z = orderedDirichletVertex Γ o F hD (next (next.symm k)) at hP
  rw [next.apply_symm_apply] at hP
  rcases hK with he | he
  · exact he
  · rcases hP with hp | hp
    · exact (hidx.2 (orderedDirichletVertex_injective Γ o F hD (hp.symm.trans he))).elim
    · exact hp

include hf in
/-- An original ideal corner is absent from ℍ, so the adjacent TRUE retained sides
are disjoint there, rather than meeting at an artificially adjoined ideal point. -/
theorem ideal_corner_retained_sides_disjoint (i : ActualIdealIndex Γ o F hD) :
    Disjoint (actualRetainedSide Γ o F hD δ ((finRotate (dirichletVertices Γ o F).card).symm i))
      (actualRetainedSide Γ o F hD δ i) := by
  apply disjoint_left.mpr
  intro z hzP hzK
  have he := adjacent_retained_sides_klein_corner Γ o F hD δ hf i z hzP hzK
  have hn := klein_norm_lt_one z
  rw [he, i.property] at hn
  exact (lt_irrefl (1 : ℝ)) hn

variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

include hf hpole hhigh havoid hdisj hcut in
/-- At a finite corner the intersection is EXACTLY the actual original shared point. -/
theorem finite_corner_retained_sides_inter (k : Fin (dirichletVertices Γ o F).card)
    (hk : ‖orderedDirichletVertex Γ o F hD k‖ < 1) :
    actualRetainedSide Γ o F hD δ ((finRotate (dirichletVertices Γ o F).card).symm k) ∩
      actualRetainedSide Γ o F hD δ k = {retainedSideStartPoint Γ o F hD P q δ hq hδ hf k} := by
  have hK : klein (retainedSideStartPoint Γ o F hD P q δ hq hδ hf k) =
      orderedDirichletVertex Γ o F hD k := by
    rw [klein_retainedSideStartPoint]
    simp only [retainedSideStart, dite_eq_right hk.ne]
  have hkIn : retainedSideStartPoint Γ o F hD P q δ hq hδ hf k ∈
      actualRetainedSide Γ o F hD δ k := by
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut k]
    exact ⟨⟨0, by norm_num⟩, retainedSideArc_zero Γ o F hD P q δ hq hδ hf k⟩
  have hpIn : retainedSideStartPoint Γ o F hD P q δ hq hδ hf k ∈
      actualRetainedSide Γ o F hD δ ((finRotate (dirichletVertices Γ o F).card).symm k) := by
    rw [← finite_corner_retained_endpoints Γ o F hD P q δ hq hδ hf k hk]
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨⟨1, by norm_num⟩, retainedSideArc_one Γ o F hD P q δ hq hδ hf _⟩
  ext z
  constructor
  · rintro ⟨hzP, hzK⟩
    apply mem_singleton_iff.mpr
    exact klein_injective
      ((adjacent_retained_sides_klein_corner Γ o F hD δ hf k z hzP hzK).trans hK.symm)
  · intro hz
    rw [mem_singleton_iff] at hz
    rw [hz]
    exact ⟨hpIn, hkIn⟩

include hf hpole hhigh havoid hdisj hcut in
/-- The COMPLETE actual frontier now consists of actual NONDEGENERATE geodesic arcs
and the genuine ideal-corner horocycle arcs, with no finite constant corner pieces. -/
theorem frontier_actualTruncatedCell_eq_arc_ranges
    (γ : ActualIdealIndex Γ o F hD → Γ) (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
    (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
      HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
      HyperbolicMargulis.inFrame (P i) (γ i) =
        -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
    (hδe : δ < 1 / 8) :
    frontier (actualTruncatedCell Γ o δ) =
      (⋃ j : Fin (dirichletVertices Γ o F).card,
        range (retainedSideArc Γ o F hD P q δ hq hδ hf j)) ∪
      ⋃ i : ActualIdealIndex Γ o F hD,
        range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
          (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
          (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))) := by
  rw [frontier_actualTruncatedCell_eq_sides_and_cuts Γ hf o F hD
    γ P q hprim hq hform hpole δ hδ hδe hcut hhigh]
  simp_rw [range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]

include hf hpole hhigh havoid hdisj hcut in
/-- The two true cut/side incident intersections are EXACTLY their respective actual
endpoints. The previous side attaches at r=t0, the next side at l=t1. -/
theorem ideal_cut_incident_intersections (i : ActualIdealIndex Γ o F hD) :
    let f := framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))
    (range f ∩ actualRetainedSide Γ o F hD δ i = {f 1}) ∧
      (range f ∩ actualRetainedSide Γ o F hD δ
        ((finRotate (dirichletVertices Γ o F).card).symm i) = {f 0}) := by
  classical
  let f := framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
    (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))
  let prev := (finRotate (dirichletVertices Γ o F).card).symm i
  have hprev : prev ≠ i.val := (actual_vertex_neighbor_indices_distinct Γ hf o F hD i).1
  obtain ⟨_, _, hL, hR⟩ := actual_ideal_cut_endpoints Γ hf o F hD i (P i) (q i) δ
    (hq i) hδ (hpole i) (hhigh i) (havoid i)
  have h0not : f 0 ∉ actualRetainedSide Γ o F hD δ i := by
    intro hh
    exact open_cyclic_side_avoids_other_side Γ o F hD hf prev i hprev (klein (f 0))
      (by simpa only [f, prev, framedHorocycleArc_zero, Equiv.apply_symm_apply] using hR) hh.1
  have h1not : f 1 ∉ actualRetainedSide Γ o F hD δ prev := by
    intro hh
    exact open_cyclic_side_avoids_other_side Γ o F hD hf i prev hprev.symm (klein (f 1))
      (by simpa only [f, framedHorocycleArc_one] using hL) hh.1
  have h1in : f 1 ∈ actualRetainedSide Γ o F hD δ i := by
    dsimp only [f]
    rw [← ideal_corner_next_endpoint Γ o F hD P q δ hq hδ hf i]
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut i]
    exact ⟨⟨0, by norm_num⟩, retainedSideArc_zero Γ o F hD P q δ hq hδ hf i⟩
  have h0in : f 0 ∈ actualRetainedSide Γ o F hD δ prev := by
    dsimp only [f]
    rw [← ideal_corner_previous_endpoint Γ o F hD P q δ hq hδ hf i]
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut prev]
    exact ⟨⟨1, by norm_num⟩, retainedSideArc_one Γ o F hD P q δ hq hδ hf prev⟩
  constructor
  · ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      have he := cut_arc_meets_retained_side_only_endpoints Γ o F hD P q δ hq hδ hf hpole hhigh
        i i t ht
      rcases he with rfl | rfl
      · exact (h0not ht).elim
      · exact mem_singleton _
    · intro hz
      rw [mem_singleton_iff] at hz
      rw [hz]
      exact ⟨⟨1, rfl⟩, h1in⟩
  · ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      have he := cut_arc_meets_retained_side_only_endpoints Γ o F hD P q δ hq hδ hf hpole hhigh
        i prev t ht
      rcases he with rfl | rfl
      · exact mem_singleton _
      · exact (h1not ht).elim
    · intro hz
      rw [mem_singleton_iff] at hz
      rw [hz]
      exact ⟨⟨0, rfl⟩, h0in⟩

include hf in
/-- Same-original-object existence: all original retained sides are true nondegenerate
actual geodesic arcs at one arbitrarily deep actual cut. The supplied geometric facts
are constructed here, rather than left as wanted hypotheses or abstract disk fields. -/
theorem exists_actual_retained_side_arcs
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ) (hq : ∀ i, q i ≠ 0),
    ∃ hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I,
      δ < depthBound ∧ δ < 1 / 8 ∧
      (∀ i, γ i ∈ finiteMeetingPrimitiveLifts Γ hf o ho ∧
        (HyperbolicMargulis.inFrame (P i) (γ i) =
            HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
          HyperbolicMargulis.inFrame (P i) (γ i) =
            -HyperbolicModel.Axial.AxisClassification.unipotent (q i))) ∧
      actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im} ∧
      (∀ i : ActualIdealIndex Γ o F hD,
        actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ) ∧
      (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i)) ∧
      Pairwise (fun i k => Disjoint
        (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))) ∧
      (∀ j : Fin (dirichletVertices Γ o F).card,
        klein '' actualRetainedSide Γ o F hD δ j =
          segment ℝ (retainedSideStart Γ o F hD P q δ hq hδ j)
            (retainedSideFinish Γ o F hD P q δ hq hδ j) ∧
        retainedSideStart Γ o F hD P q δ hq hδ j ≠ retainedSideFinish Γ o F hD P q δ hq hδ j ∧
        Continuous (retainedSideArc Γ o F hD P q δ hq hδ hf j) ∧
        Function.Injective (retainedSideArc Γ o F hD P q δ hq hδ hf j) ∧
        range (retainedSideArc Γ o F hD P q δ hq hδ hf j) = actualRetainedSide Γ o F hD δ j ∧
        ∃ f : ℝ → ℍ, Isometry f ∧
          ∀ t, retainedSideArc Γ o F hD P q δ hq hδ hf j t ∈ range f) ∧
      frontier (actualTruncatedCell Γ o δ) =
        (⋃ j : Fin (dirichletVertices Γ o F).card,
          range (retainedSideArc Γ o F hD P q δ hq hδ hf j)) ∪
        ⋃ i : ActualIdealIndex Γ o F hD,
          range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
            (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
            (idealCornerLeft Γ o F hD i (P i)) (idealCornerRight Γ o F hD i (P i))) := by
  classical
  obtain ⟨γ, P, q, hdata⟩ := exists_actual_ideal_frame_family Γ hf o ho F hD
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hdata i).1).1
  have hq (i) := (hdata i).2.1
  have hform (i) := (hdata i).2.2.1
  have hpole (i) := (hdata i).2.2.2
  obtain ⟨δ, hδ, hδB, hδe, hcut, hhigh, havoid, hdisj⟩ :=
    exists_exact_ideal_truncation_depth Γ hf o ho F hD γ P q hprim hq hform hpole depthBound hBound
  refine ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe,
    (fun i => ⟨(hdata i).1, hform i⟩), hcut, hhigh, havoid, hdisj, ?_, ?_⟩
  · intro j
    exact ⟨klein_actualRetainedSide_eq_segment Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j,
      retainedSideEndpoints_ne Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j,
      continuous_retainedSideArc Γ o F hD P q δ hq hδ hf j,
      injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j,
      range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j,
      retainedSideArc_isometric_line Γ o F hD P q δ hq hδ hf j⟩
  · exact frontier_actualTruncatedCell_eq_arc_ranges Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe

end WP.Geometry.HyperbolicDirichlet
