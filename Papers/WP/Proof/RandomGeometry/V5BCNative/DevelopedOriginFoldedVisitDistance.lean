import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedArmFrame
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedCuspDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginClippedSpine

/-! Both ends of an original clipped folded visit are within its true
clipping depth plus the actual clipped edge length. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.RetainedSides

/-- The chosen cubic point is exactly the true original dual center in
the original identity atlas lift. -/
theorem finiteOriginClippedSpinePoint_cubic_dual_center (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) :
    klein (finiteOriginClippedSpinePoint t R v) = finiteOriginKleinDualCenter t R (v,1) := by
  have h := (actual_finite_atlas_plane_eq_dual_support t R (v,1)).2.2
  simp only [hV] at h
  obtain ⟨a,ha₀,ha₁,ha⟩ := h
  let p := finiteOriginClippedSpineChartPoint t v
  have hCoord := finiteOriginClippedSpineChartPoint_cubic t v ab hV
  have hp : p = a := UpperHalfPlane.ext_re_im (hCoord.1.trans ha₀.symm) (hCoord.2.trans ha₁.symm)
  rw [ha]
  change klein (R.geometry.atlas.chart v • p) =
    klein (((((1:R.cusps.lift.group):SL(2,ℝ))*finiteOriginKleinChart t R v) : SL(2,ℝ)) • a)
  rw [hp,Subgroup.coe_one,one_mul]
  congr 1
  change R.geometry.atlas.chart v • a =
    (QuotientGroup.mk (finiteOriginKleinChart t R v):PSL2) • a
  rw [finiteOriginKleinChart_mk]

/-- A point on either actual visit of a folded arm is within its exact
unit-cusp depth plus the finite clipped length of both clipped endpoints.
The seam can be oriented either way, so the old root is also covered. -/
theorem finiteOrigin_folded_visit_dist_le_depth_add_edge (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (v w : Vertex (.inl t.val)) (j : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w 0 ∨ AdjacentSides (.inl t.val) w 0 v j)
    (hw : IsLeaf (.inl t.val) w) (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab)
    (z : ℍ) :
    let R := F.realize t
    let p := finiteOriginClippedSpinePoint t R v
    let c := finiteOriginClippedSpinePoint t R w
    klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,1)) (finiteOriginKleinDualCenter t R (w,1)) →
    dist z p ≤ finiteOriginUnitCuspDepth F t z + dist p c ∧
      dist z c ≤ finiteOriginUnitCuspDepth F t z + dist p c := by
  intro R p c hz
  let B := finiteOriginKleinChart t R w
  let D := R.geometry.atlas.chart w
  let a := B⁻¹ • p
  let y := B⁻¹ • z
  let u : ℍ := ⟨⟨1/2,1⟩,by norm_num⟩
  have hB : (QuotientGroup.mk B:PSL2) = D := finiteOriginKleinChart_mk t R w
  have hActs (r : ℍ) : B • r = D • r := by
    change (QuotientGroup.mk B:PSL2) • r = D • r
    rw [hB]
  have hInv (r : ℍ) : B⁻¹ • r = D⁻¹ • r := by
    change (QuotientGroup.mk B⁻¹:PSL2) • r = D⁻¹ • r
    rw [QuotientGroup.mk_inv,hB]
  have hc : c = B • u := (finiteOriginClippedSpinePoint_leaf t R w hw).trans (hActs u).symm
  have hC : finiteOriginKleinDualCenter t R (w,1) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I := by
    have h := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
    rw [show vertexAngles (.inl t.val) w = none from hw] at h
    simp only [h,finiteOriginKleinTileCorner,Subgroup.coe_one,one_mul]
    rfl
  rw [←finiteOriginClippedSpinePoint_cubic_dual_center t R v ab hV,hC] at hz
  have hTail := (framed_vertical_tail_iff B p z).mp hz
  have hA : a.re = 1/2 := by
    change (B⁻¹ • p).re = _
    rw [hInv]
    exact actual_cubic_center_re_in_folded_leaf_frame t R v w j hSide hw ab hV
      (finiteOriginClippedSpineChartPoint t v) (finiteOriginClippedSpineChartPoint_cubic t v ab hV)
  have hY : y.re = 1/2 := hTail.1.trans hA
  have hLog : Real.log a.im ≤ Real.log y.im := Real.log_le_log a.im_pos hTail.2
  have hAU' : dist a u = |Real.log a.im| := by
    rw [UpperHalfPlane.dist_of_re_eq (hA.trans (show u.re = 1/2 from rfl).symm),
      Real.dist_eq,show u.im = 1 from rfl,Real.log_one,sub_zero]
  have hEdge : dist p c = |Real.log a.im| := by
    rw [hc,←show B • a = p from smul_inv_smul B _,(isometry_smul ℍ B).dist_eq]
    exact hAU'
  have hToP : dist z p = Real.log y.im-Real.log a.im := by
    rw [←(isometry_smul ℍ B⁻¹).dist_eq z p]
    change dist y a = _
    rw [UpperHalfPlane.dist_of_re_eq (hY.trans hA.symm),Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hLog)]
  have hToC : dist z c = |Real.log y.im| := by
    rw [←(isometry_smul ℍ B⁻¹).dist_eq z c,hc,inv_smul_smul]
    change dist y u = _
    rw [UpperHalfPlane.dist_of_re_eq (hY.trans (show u.re = 1/2 from rfl).symm),
      Real.dist_eq,show u.im = 1 from rfl,Real.log_one,sub_zero]
  have hDepth := finiteOrigin_unit_cusp_depth_nonneg F t z
  rw [hToP,hToC,hEdge]
  by_cases hUp : 1 ≤ y.im
  · obtain ⟨i,hi⟩ := R.leafLabels.surjective ⟨w,hw⟩
    have hLabel : (R.leafLabels i).val = w := congrArg Subtype.val hi
    have hYdepth := finiteOrigin_unit_cusp_depth_at_folded_leaf F t i y hUp
    change finiteOriginUnitCuspDepth F t (R.geometry.atlas.chart (R.leafLabels i).val • y) =
      Real.log y.im at hYdepth
    rw [hLabel,←hActs,show B • y = z from smul_inv_smul B _] at hYdepth
    rw [hYdepth,abs_of_nonneg (Real.log_nonneg hUp)]
    constructor <;> linarith only [neg_le_abs (Real.log a.im),abs_nonneg (Real.log a.im)]
  · have hYlog := Real.log_nonpos y.im_pos.le (le_of_not_ge hUp)
    rw [abs_of_nonpos hYlog]
    constructor <;> linarith only [hYlog,hLog,hDepth,neg_le_abs (Real.log a.im)]

end WP.V5.Brownian.BC
