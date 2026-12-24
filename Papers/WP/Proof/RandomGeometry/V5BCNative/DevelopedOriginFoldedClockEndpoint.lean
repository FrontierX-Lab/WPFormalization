import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAlignedVisitPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedContourClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedClockHeight

/-! The original nearest-leaf time reads the actual ideal end of the
same folded cusp, in the same increasing physical contour clock. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

private theorem original_opposite_return_visit_mem (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) : (p,false) ∈ finiteContourOppositeVisits t := by
  classical
  have h : (p,true) ∈ finiteContourEdgeVisits t := by
    apply List.mem_of_mem_filter
    rw [finiteContourEdgeVisits_filter_actual_edge,ite_eq_left hp]
    simp
  unfold finiteContourOppositeVisits
  rw [contourOppositeVisits_eq_reverse]
  exact List.mem_map.mpr ⟨(p,true),List.mem_reverse.mpr h,rfl⟩

/-- A nonroot original leaf time for the opposite contour is precisely
the developed ideal coordinate of that actual labelled folded cusp.
This uses the same jointly realized corner phase function as the
paired directed visit windows. -/
theorem finiteOrigin_contour_leaf_abscissa_is_actual_fold (F : ClassicalFiniteGeometrySource)
    (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (hRange : ∀ a, f t a ∈ Ico (0:ℝ) 1)
    (n : ℕ) (i : Fin (n+1)) (p : List Bool) (hp : finitePhysicalLeafAddressAt t i = some p) :
    let R := F.realize t
    let T := decode t.val.1 t.val.2
    let j := tagParentSide p
    (∀ q ∈ finiteContourOppositeVisits t.val,
      ∃ (v w : Vertex (.inl t.val)),
        v.val = tagParent q.1 ∧ w.val = some q.1 ∧ AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
        finiteOriginDirectedPhaseWindow t R v w q.2
          (finiteOriginKleinTileCorner t R (v,1) (if q.2 then tagParentSide q.1+1 else tagParentSide q.1))
          (f t (contourVisitStartTag T q)) (f t (contourVisitEndTag T q))) →
    ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
      let S := (finiteOriginUnitFrame t R)⁻¹*(δ:SL(2,ℝ))
      w.val = some p ∧ IsLeaf (.inl t.val) w ∧ AdjacentSides (.inl t.val) v j w 0 ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (finiteOriginKleinTileCorner t R (v,1) (j+1)) = Complex.I ∧
      let u := finiteOriginIndexedContourAbscissa f t (actualOppositeContourLeafTimes n t i)
      u = finiteOriginKleinRootAbscissa S (finiteOriginKleinTileCorner t R (w,1) 2) ∧
      originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R) u = 0 := by
  intro R T j hGeom
  obtain ⟨a,ha,hTime⟩ := actualOppositeContourLeafTimes_at_entry_end n t i p hp
  have hEntry : (p,true) ∈ finiteContourOppositeVisits t.val := by
    rw [←ha]
    exact List.get_mem _ _
  have hP : ValidAddress (.inl t.val) p := finiteContourOppositeVisits_valid_address t.val (p,true) hEntry
  obtain ⟨v,w,hV,hW,hSide,hWindow⟩ := hGeom (p,true) hEntry
  obtain ⟨v',w',hV',hW',_,hBack⟩ := hGeom (p,false) (original_opposite_return_visit_mem t.val p hP)
  have heV : v' = v := Subtype.ext (hV'.trans hV.symm)
  have heW : w' = w := Subtype.ext (hW'.trans hW.symm)
  subst v' w'
  obtain ⟨ε,_,_,hCompanion,_⟩ := hBack
  have hAt : finiteOppositeVisitAt t.val a.val = (p,true) := by
    unfold finiteOppositeVisitAt
    rw [List.getElem?_eq_getElem a.isLt,Option.getD_some]
    exact ha
  let x := finiteOriginIndexedVisitPhase f t
  have hX : x a.val = f t (contourVisitStartTag T (p,true)) := by
    dsimp only [x,finiteOriginIndexedVisitPhase]
    rw [hAt]
  have hY : x (a.val+1) = f t (contourVisitEndTag T (p,true)) := by
    dsimp only [x]
    rw [finiteOriginIndexedVisitPhase_next f t a.isLt,hAt]
  have hR (k : ℕ) : x k ∈ Ico (0:ℝ) 1 := hRange _
  have hWindow' : finiteOriginDirectedPhaseWindow t R v w true
      (finiteOriginKleinTileCorner t R (v,1) (j+1)) (x a.val) (x (a.val+1)) := by
    rw [hX,hY]
    exact hWindow
  obtain ⟨δ,hF,hStart,hEnd,hOcc⟩ := finiteOrigin_directed_marked_visit_align_real_clock t R hN v w
    j 0 hSide true ε x a.val (hR _) (hR _) hCompanion hWindow'
  obtain ⟨w₀,hFold,hW₀⟩ := finitePhysicalLeafAddressAt_leaf t i
  have hw : IsLeaf (.inl t.val) w := by
    have hx : w₀ = w := Subtype.ext (hW₀.trans (hp.trans hW.symm))
    exact hx ▸ hFold
  have hD : finiteOriginKleinDualCenter t R (w,1) = finiteOriginKleinTileCorner t R (w,1) 2 := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
    simpa only [show vertexAngles (.inl t.val) w = none from hw] using h
  let P := finiteOriginUnitFrame t R
  let S := P⁻¹*(ε:SL(2,ℝ))
  let A := P⁻¹*(δ:SL(2,ℝ))
  let B := A*S⁻¹
  let l := liftContourAbscissas x a.val
  let u := liftContourAbscissas x (a.val+1)
  let q := finiteOriginKleinTileCorner t R (w,1) 2
  have hlu : l < u := (liftContourAbscissas_next x a.val).1
  have hC : (vertexAngles (.inl t.val) v).isSome := by
    have h := actual_finiteAtlas_ordinary_side_has_cubic t.val hN v w j 0 hSide
    simpa only [show vertexAngles (.inl t.val) w = none from hw,
      Option.isSome_none,Bool.false_eq_true,or_false] using h
  obtain ⟨ab,hab⟩ := Option.isSome_iff_exists.mp hC
  have hZ := (actual_finite_atlas_plane_eq_dual_support t R (v,1)).2.2
  simp only [hab] at hZ
  obtain ⟨z,_,_,hz⟩ := hZ
  let y := (((1:R.cusps.lift.group):SL(2,ℝ))*finiteOriginKleinChart t R v) • z
  have hy : finiteOriginKleinDualCenter t R (v,1) = klein y := hz
  have hl : l = (A • y).re := by
    change l = finiteOriginKleinRootAbscissa A (finiteOriginKleinDualCenter t R (v,1)) at hStart
    rwa [hy,finiteOriginKleinRootAbscissa_finite] at hStart
  have hu : u = finiteOriginKleinRootAbscissa A q := by
    change u = finiteOriginKleinRootAbscissa A (finiteOriginKleinDualCenter t R (w,1)) at hEnd
    rwa [hD] at hEnd
  have hStrip : finiteOriginMarkedVisitStripGeometry t R B⁻¹ l u :=
    (actual_finite_ordinary_marked_visit_strip_geometry t R hN v w j 0 hSide
      1 ε δ hCompanion hF).2 l u hlu hOcc
  have hAngle : finiteOriginMarkedArcAngle B⁻¹ u = Real.pi/2 := by
    rw [hu]
    apply (actual_finite_ordinary_marked_visit_ideal_angles t R hN v w j 0 hSide 1 ε δ y q
      (finiteOriginKleinTileCorner_norm t R (w,1) 2) (.inl ⟨hy,hD⟩)
      hCompanion hF).2.1
    change (A • y).re < finiteOriginKleinRootAbscissa A q
    rwa [←hl,←hu]
  have hZero : originRedHeight R.cusps.lift.group P u = 0 :=
    (finiteOrigin_complete_marked_strip_ideal_height_zero t R B⁻¹ l u hlu hStrip).2 hAngle
  have hLength : 0 < ((finiteContourOppositeVisits t.val).length:ℝ) :=
    Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  have hParam : ((finiteContourOppositeVisits t.val).length:ℝ)*
      (actualOppositeContourLeafTimes n t i:ℝ) = ((a.val+1:ℕ):ℝ) := by
    rw [hTime,Nat.cast_add,Nat.cast_one]
    field_simp [hLength.ne']
  have hClock : finiteOriginIndexedContourAbscissa f t (actualOppositeContourLeafTimes n t i) = u := by
    rw [finiteOriginIndexedContourAbscissa,ite_eq_left hN,hParam,interpolateContourAbscissas_at_integer]
  refine ⟨v,w,δ,hW,hw,hSide,hF,hClock.trans hu,?_⟩
  rw [hClock]
  exact hZero

end WP.V5.Brownian.BC
