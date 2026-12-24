import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunaySeamOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedUnitEdge

/-! The actual parent three-site point is on the vertical line through
the folded leaf's midpoint and its original unit horocycle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry SideDevelopment
open WP.V5.Local WP.V5.Local.Representation

private theorem sideFrame_zero_real_of_unit_norm (z : ℍ)
    (hz : z.re^2+z.im^2 = 1) : (sideFrame 0 • z).re = 1/2 := by
  rw [sideFrame,mk_smul]
  change ((sideFrameSL 0 • z : ℍ):ℂ).re = 1/2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [sideFrameSL,Complex.div_re,Complex.normSq_apply]
  have hDen : (-z.re+1)*(-z.re+1)+z.im*z.im ≠ 0 := by
    rw [←sq,←sq]
    positivity
  apply (div_eq_iff hDen).mpr
  nlinarith only [hz]

/-- For the actual parent-to-fold seam, the cubic point lies on the exact
vertical line of the folded cusp when read in the sewn leaf chart. -/
theorem actual_cubic_center_re_in_folded_leaf_frame (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w 0 ∨ AdjacentSides (.inl t.val) w 0 v j)
    (hw : IsLeaf (.inl t.val) w)
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (z : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2) :
    ((R.geometry.atlas.chart w)⁻¹ • (R.geometry.atlas.chart v • z)).re = 1/2 := by
  let c := vertexCentre (.inl t.val) v j
  let X := (sideFrame j)⁻¹ • z
  let Y := reversal c • X
  let ρ := Real.exp (-c)
  have hC : vertexCentre (.inl t.val) w 0 = 0 := by
    rw [vertexCentre,show vertexAngles (.inl t.val) w = none from hw]
  have hChart : (R.geometry.atlas.chart w)⁻¹ * R.geometry.atlas.chart v = seamMap j 0 c := by
    rcases hSide with h | h
    · rw [chart_step R.geometry.atlas v w j 0 h,hC,add_zero,developingStep,mul_inv_rev,
        inv_inv,mul_assoc,inv_mul_cancel,mul_one]
    · rw [chart_step R.geometry.atlas w v 0 j h,hC,zero_add,←mul_assoc,inv_mul_cancel,one_mul,
        developingStep,seamMap,mul_inv_rev,mul_inv_rev,inv_inv,actual_side_reversal_inv_eq_self,seamMap]
      dsimp only [c]
      group
  have hCoord := actual_cubic_origin_point_in_seam_frame t v ab hV z hz.1 hz.2 j
  change X.re = ρ * Real.cos (cubicSeamOppositeAngle ab j) ∧
    X.im = ρ * Real.sin (cubicSeamOppositeAngle ab j) at hCoord
  have hSq : X.re^2+X.im^2 = ρ^2 := by
    rw [hCoord.1,hCoord.2,mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  have hY : Y.re^2+Y.im^2 = 1 := by
    have h := actual_side_reversal_coordinates c X
    change Y.re = -ρ*X.re/(X.re^2+X.im^2) ∧ Y.im = ρ*X.im/(X.re^2+X.im^2) at h
    rw [h.1,h.2,hSq,div_pow,div_pow,←add_div,neg_mul,neg_sq,mul_pow,mul_pow,←mul_add,hSq]
    field_simp [show ρ ≠ 0 from Real.exp_ne_zero (-c)]
  have hMap : (R.geometry.atlas.chart w)⁻¹ • (R.geometry.atlas.chart v • z) = sideFrame 0 • Y := by
    rw [←mul_smul,hChart]
    simp only [seamMap,X,Y,mul_smul]
  rw [hMap]
  exact sideFrame_zero_real_of_unit_norm Y hY

end WP.V5.Brownian.BC
