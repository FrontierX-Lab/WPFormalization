import Papers.WP.Proof.Geometry.ActualUniformIdealCuts

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The original support line becomes a true vertical geodesic in the actual cusp frame. -/
theorem ideal_support_orientation_formula (a : ℂ) (ha : a.im < 1) (z : ℍ) :
    orient Complex.I a (klein z) =
      (2 * (1 - a.im) / kleinDenom z) * (z.re - idealVerticalCoordinate a) := by
  unfold orient cross idealVerticalCoordinate klein
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
  field_simp [ne_of_gt (sub_pos.mpr ha), ne_of_gt (kleinDenom_pos z)]
  dsimp only [kleinDenom]
  ring

/-- Collinearity is genuinely transported by the original SL closed-disk action. -/
theorem slKleinAction_orient_zero_iff (P : SL(2, ℝ)) (a b c : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) a)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) b)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) c) = 0 ↔ orient a b c = 0 := by
  have hd : (Matrix.SpecialLinearGroup.mapGL ℝ P).val.det = 1 := by simp
  have hp := (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ P)
    a b c ha hb hc).1
  have hn := (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ P)
    a b c ha hb hc).2
  simp only [hd, one_pow, one_mul] at hp hn
  constructor
  · intro he
    apply le_antisymm (le_of_not_gt fun hh => by have := hp.mpr hh; linarith)
      (le_of_not_gt fun hh => by have := hn.mpr hh; linarith)
  · intro he
    apply le_antisymm (le_of_not_gt fun hh => by have := hp.mp hh; linarith)
      (le_of_not_gt fun hh => by have := hn.mp hh; linarith)

/-- A point of the actual horocycle, parametrized by its genuine horizontal coordinate. -/
def framedHorocyclePoint (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (x : ℝ) : ℍ :=
  P • ⟨⟨x, Y⟩, hY⟩

@[simp] theorem framedHorocyclePoint_re (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (x : ℝ) :
    (P⁻¹ • framedHorocyclePoint P Y hY x).re = x := by
  unfold framedHorocyclePoint
  rw [inv_smul_smul]
  rfl

@[simp] theorem framedHorocyclePoint_im (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) (x : ℝ) :
    (P⁻¹ • framedHorocyclePoint P Y hY x).im = Y := by
  unfold framedHorocyclePoint
  rw [inv_smul_smul]
  rfl

theorem framedHorocyclePoint_injective (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) :
    Function.Injective (framedHorocyclePoint P Y hY) := by
  intro x y he
  have hh := congrArg (fun z : ℍ => (P⁻¹ • z).re) he
  simpa using hh

/-- The cut on a normalized vertical side lies on the original actual geodesic support. -/
theorem framedHorocyclePoint_on_support (P : SL(2, ℝ)) (c a : ℂ)
    (hc : ‖c‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hne : a ≠ c)
    (hpole : c = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (Y : ℝ) (hY : 0 < Y) :
    orient c a (klein (framedHorocyclePoint P Y hY
      (idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) a)))) = 0 := by
  let z := framedHorocyclePoint P Y hY
    (idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) a))
  have hbase : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) c = Complex.I := by
    rw [hpole, map_inv, kleinAction_inv_closedDisk _ (by simp)]
  apply (slKleinAction_orient_zero_iff P⁻¹ c a (klein z) hc ha (klein_norm_lt_one z).le).mp
  rw [hbase, kleinAction_klein]
  change orient Complex.I (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) a)
    (klein (P⁻¹ • z)) = 0
  have hna : ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) a‖ ≤ 1 := by
    have hh := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
      (by simpa using ha)
    simpa using hh
  have hneI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) a ≠ Complex.I := by
    intro he
    exact hne (kleinAction_injOn_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
      (by simpa using ha) (by simpa using hc) (he.trans hbase.symm))
  rw [ideal_support_orientation_formula _ (im_lt_one_of_closed_disk_ne_I _ hna hneI)]
  simp [z]

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- An actual point in the original cell lies on an original cyclic side exactly when
its original support orientation vanishes. -/
theorem mem_actualCyclicEdge_of_support_zero (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ) (hz : z ∈ dirichletCell Γ o)
    (hs : orient (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
      (klein z) = 0) : klein z ∈ actualCyclicEdge Γ o F hD i := by
  have hw : klein z ∈ fullKleinPolyhedron Γ o F := by
    intro γ hγ
    exact (dist_le_iff_klein_halfplane o (γ • o) z).mp ((hD ▸ hz) γ hγ)
  obtain ⟨t, ht, he⟩ := actual_cyclic_comparison_orientation Γ hf o F hD i
    (actualEdgeLabel Γ hf o F hD i) (actualEdgeLabel_contact Γ hf o F hD i)
  have hh := (mul_eq_zero.mp ((he (klein z)).symm.trans hs)).resolve_left ht.ne
  have hm : klein z ∈ closedDirichletContact Γ o F (actualEdgeLabel Γ hf o F hD i) := ⟨hw, hh⟩
  rwa [actualEdgeLabel_contact] at hm

/-- Real high-cut points on the next and previous original OPEN sides. The ordering is
next=left coordinate and previous=right coordinate, including mixed finite/ideal neighbors. -/
theorem actual_ideal_cut_endpoints (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : ActualIdealIndex Γ o F hD) (P : SL(2, ℝ)) (q δ : ℝ) (hq : q ≠ 0) (hδ : 0 < δ)
    (hpole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (hhigh : actualIdealStripThreshold Γ hf o F hD i P hpole < actualHorocycleHeight q δ)
    (havoid : Disjoint (actualClosedCuspCap P (actualHorocycleHeight q δ))
      (actualIdealForbidden Γ o F hD i)) :
    let Y := actualHorocycleHeight q δ
    let hY := actualHorocycleHeight_pos q δ hq hδ
    let zL := framedHorocyclePoint P Y hY (idealCornerLeft Γ o F hD i P)
    let zR := framedHorocyclePoint P Y hY (idealCornerRight Γ o F hD i P)
    zL ∈ dirichletCell Γ o ∧ zR ∈ dirichletCell Γ o ∧
      klein zL ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ∧
      klein zR ∈ openSegment ℝ
        (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
        (orderedDirichletVertex Γ o F hD i) := by
  classical
  dsimp only
  let Y := actualHorocycleHeight q δ
  let hY := actualHorocycleHeight_pos q δ hq hδ
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let zL := framedHorocyclePoint P Y hY (idealCornerLeft Γ o F hD i P)
  let zR := framedHorocyclePoint P Y hY (idealCornerRight Γ o F hD i P)
  have hlr := (exists_ideal_corner_high_strip Γ hf o F hD i P hpole).1
  have hstrip := (actualIdealStripThreshold_spec Γ hf o F hD i P hpole).2
  have hzL : zL ∈ dirichletCell Γ o := (hstrip zL (by simpa [zL] using hhigh)).mpr (by
    simpa [zL] using (show idealCornerLeft Γ o F hD i P ≤ idealCornerLeft Γ o F hD i P ∧
      idealCornerLeft Γ o F hD i P ≤ idealCornerRight Γ o F hD i P from ⟨le_rfl, hlr.le⟩))
  have hzR : zR ∈ dirichletCell Γ o := (hstrip zR (by simpa [zR] using hhigh)).mpr (by
    simpa [zR] using (show idealCornerLeft Γ o F hD i P ≤ idealCornerRight Γ o F hD i P ∧
      idealCornerRight Γ o F hD i P ≤ idealCornerRight Γ o F hD i P from ⟨hlr.le, le_rfl⟩))
  have hn (j) : ‖p j‖ ≤ 1 := dirichletVertices_norm_le_one Γ hf o F hD _
    (dirichletVertexEnumeration Γ o F hD j).2
  have hL : klein zL ∈ actualCyclicEdge Γ o F hD i :=
    mem_actualCyclicEdge_of_support_zero Γ hf o F hD i zL hzL
      (framedHorocyclePoint_on_support P (p i) (p (next i)) (hn _) (hn _)
        (orderedDirichletVertex_adjacent_ne Γ hf o F hD i).symm hpole Y hY)
  have hR : klein zR ∈ actualCyclicEdge Γ o F hD (next.symm i) := by
    apply mem_actualCyclicEdge_of_support_zero Γ hf o F hD (next.symm i) zR hzR
    change orient (p (next.symm i)) (p (next (next.symm i))) (klein zR) = 0
    rw [next.apply_symm_apply]
    rw [orient_reverse]
    exact neg_eq_zero.mpr (framedHorocyclePoint_on_support P (p i) (p (next.symm i))
      (hn _) (hn _) (fun he =>
        (actual_vertex_neighbor_indices_distinct Γ hf o F hD i).1
          (orderedDirichletVertex_injective Γ o F hD he)) hpole Y hY)
  change klein zR ∈ segment ℝ (p (next.symm i)) (p (next (next.symm i))) at hR
  rw [next.apply_symm_apply] at hR
  have hne (z : ℍ) (hz : (P⁻¹ • z).im = Y) (j) (hj : j ≠ i.val) : klein z ≠ p j := by
    intro he
    have hm : klein z ∈ actualClosedCuspCap P Y := subset_closure ⟨z, hz.ge, rfl⟩
    apply disjoint_left.mp havoid hm
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, mem_singleton_iff.mpr he⟩))
  have hni (z : ℍ) : klein z ≠ p i := by
    intro he
    have hh := klein_norm_lt_one z
    rw [he, i.property] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  refine ⟨hzL, hzR, mem_openSegment_of_ne_left_right (hni zL).symm
    (hne zL (by simp [zL]) (next i) ?_).symm hL,
    mem_openSegment_of_ne_left_right (hne zR (by simp [zR]) (next.symm i)
      (actual_vertex_neighbor_indices_distinct Γ hf o F hD i).1).symm (hni zR).symm hR⟩
  intro he
  exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i (congrArg p he).symm

end WP.Geometry.HyperbolicDirichlet
