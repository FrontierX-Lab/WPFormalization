import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeParameterSpace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShapeDecoration

/-! Each actual quotient triangle's original edges read from its exact
finite relative shape vector, with the one common positive face factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n k : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

/-- The actual relative vector in finite Euclidean coordinates. -/
def actualOriginShapeCoordinates (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (l : Fin k) : ℝ :=
  actualOriginShapeParameterValue S i (e.symm l)

private theorem actual_origin_shape_coordinates_option
    (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (a : Option (ActualOriginShapeParameterIndex S i)) :
    actualOriginRelativeContact (actualOriginShapeCoordinates S i e) (a.map e) =
      a.elim 0 (actualOriginShapeParameterValue S i) := by
  cases a
  · rfl
  · simp only [actualOriginRelativeContact,actualOriginShapeCoordinates,Option.map_some,
      Option.elim_some,Equiv.symm_apply_apply]

/-- A quotient triangle has original actual labelled rows and one common
scale. The original shape codes read every edge of that exact triangle. -/
def ActualOriginQuotientShapeWitness (t : ActualOriginQuotientFanCell S i) (x : Fin k → ℝ) : Prop :=
  ∃ (l : Fin 3 → Fin n) (g : Fin 3 → Γ) (d : ℝ), 0 < d ∧
    (∀ j, originKleinPole (actualOriginShapeCuspRow S i (l j) (g j)) =
      actualOriginQuotientFanVertex S i t j) ∧
    ∀ a b : Fin 3, actualOriginQuotientFanVertex S i t a ≠ actualOriginQuotientFanVertex S i t b →
      ∃ E : ActualOriginIntrinsicEdgeCode k, 0 < actualOriginIntrinsicEdge E x ∧
        actualOriginPhysicalLambda (actualOriginShapeCuspRow S i (l a) (g a))
          (actualOriginShapeCuspRow S i (l b) (g b)) = d * actualOriginIntrinsicEdge E x

private theorem actual_origin_positive_shape_angle_of_site (C : ActualOriginPositiveCenter S i)
    (g : Γ) (u : ActualOriginPositiveShapeContact S i C)
    (hu : originKleinPole (actualOriginLabelledCuspRow S i g) = u.val) :
    actualOriginContactAngle (actualOriginPositiveCenterLift S i C)
        (actualOriginLabelledCuspRow S i g) = actualOriginPositiveShapeAngle S i C u := by
  let Q := (actualOriginPositiveCenterLift S i C).toSL2R
  unfold actualOriginContactAngle actualOriginPositiveShapeAngle
  have h := originKleinPole_precompose Q⁻¹ (actualOriginLabelledCuspRow S i g)
  rw [inv_inv,hu] at h
  rw [h]

private theorem actual_origin_quotient_positive_shape_witness
    (e : ActualOriginShapeParameterIndex S i ≃ Fin k) (t : ActualOriginPositiveFanCell S i) :
    ActualOriginQuotientShapeWitness S i (.inl t) (actualOriginShapeCoordinates S i e) := by
  let _ := S.discrete
  let _ := S.free
  let C := t.1
  let z := actualOriginPositiveCenterLift S i C
  let V := actualOriginQuotientFanVertex S i (.inl t)
  let M := actualOriginLabelledCuspRow S i
  let x := actualOriginShapeCoordinates S i e
  let a₀ := actualOriginPositiveShapeAnchor S i C
  have hV (j : Fin 3) : V j ∈ actualOriginNearestPoles Γ P z := by
    have h := t.2.property.2
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  choose g hg hNear using hV
  have hContact (j : Fin 3) : V j ∈ actualOriginNearestPoles Γ P z :=
    ⟨g j,hg j,hNear j⟩
  obtain ⟨g₀,hg₀,hNear₀⟩ := a₀.property
  let D := (originKleinDecoration (M g₀ * z.toSL2R))⁻¹
  have hD : 0 < D := inv_pos.mpr (originKleinDecoration_pos _)
  let code (j : Fin 3) := (actualOriginPositiveShapeIndex S i C ⟨V j,hContact j⟩).map e
  let a (j : Fin 3) := actualOriginContactAngle z (M (g j)) - actualOriginContactAngle z (M g₀)
  have ha (j : Fin 3) : actualOriginRelativeContact x (code j) = a j := by
    rw [actual_origin_shape_coordinates_option,actual_origin_positive_shape_index_readout]
    rw [←actual_origin_positive_shape_angle_of_site S i C (g j) ⟨V j,hContact j⟩ (hg j).symm,
      ←actual_origin_positive_shape_angle_of_site S i C g₀ a₀ hg₀.symm]
  refine ⟨fun _ => i,g,D,hD,?_ ,?_⟩
  · intro j
    rw [actual_origin_shape_cusp_row_at_origin]
    exact (hg j).symm
  · intro j l hjl
    let E : ActualOriginIntrinsicEdgeCode k := .inl (code j,code l)
    have hLambda : actualOriginPhysicalLambda (M (g j)) (M (g l)) =
        D * actualOriginIntrinsicEdge E x := by
      have h := actual_origin_positive_contact_lambda_eq_relative_angle Γ P z (g j) (g l) g₀
        (hNear j) (hNear l) hNear₀
      change actualOriginPhysicalLambda (M (g j)) (M (g l)) =
        D * (2 * |Real.sin ((a l - a j)/2)|) at h
      change _ = D * (2 * |Real.sin ((actualOriginRelativeContact x (code l) -
        actualOriginRelativeContact x (code j))/2)|)
      rw [ha,ha]
      exact h
    have hNe : originKleinPole (M (g j)) ≠ originKleinPole (M (g l)) := by
      change originKleinPole (P⁻¹ * ((g j)⁻¹ : Γ).val) ≠ originKleinPole (P⁻¹ * ((g l)⁻¹ : Γ).val)
      rwa [←hg j,←hg l]
    have hPos := actual_origin_physical_lambda_pos (M (g j)) (M (g l)) hNe
    rw [hLambda] at hPos
    have hE : 0 < actualOriginIntrinsicEdge E x := by
      rcases mul_pos_iff.mp hPos with h | h
      · exact h.2
      · exact (hD.not_gt h.1).elim
    refine ⟨E,hE,?_⟩
    rwa [actual_origin_shape_cusp_row_at_origin,actual_origin_shape_cusp_row_at_origin]

private theorem actual_origin_origin_row_pole_of_nonzero_apex_lambda (M Q : SL(2, ℝ))
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : a = -((M * Q) 1 1 / (M * Q) 1 0))
    (hPos : 0 < actualOriginPhysicalLambda M (actualOriginDecorationScaleSL s hs.ne' * Q⁻¹)) :
    originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal a) := by
  have hL : actualOriginPhysicalLambda M Q⁻¹ = |(M * Q) 1 0| := by
    rw [←actual_origin_physical_lambda_right_frame M Q⁻¹ Q,inv_mul_cancel]
    norm_num [actualOriginPhysicalLambda,Matrix.SpecialLinearGroup.coe_one]
  have hNe : (M * Q) 1 0 ≠ 0 := by
    intro h
    rw [actual_origin_physical_lambda_comm M,actual_origin_physical_lambda_left_scale,
      actual_origin_physical_lambda_comm Q⁻¹,hL,h,abs_zero,mul_zero] at hPos
    · exact lt_irrefl 0 hPos
    · exact hs
  have h := originKleinPole_precompose Q (M * Q)
  rw [mul_inv_cancel_right,originPole_eq_finiteKleinIdeal _ hNe,←ha] at h
  exact h

set_option maxHeartbeats 1250000 in
-- The three edges of the original retained triangle use a dependent original cusp label.
private theorem actual_origin_quotient_retained_shape_witness
    (e : ActualOriginShapeParameterIndex S i ≃ Fin k) (t : ActualOriginNullFanCell S i) :
    ActualOriginQuotientShapeWitness S i (.inr t) (actualOriginShapeCoordinates S i e) := by
  let _ := S.discrete
  let _ := S.free
  let j := t.1
  let Q := S.atlas.scaling (S.labels j)
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  let a := t.2.val.1
  let b := t.2.val.2
  let A := (actualOriginPeriodShapeAnchor S i j).val
  let M := actualOriginLabelledCuspRow S i
  let x := actualOriginShapeCoordinates S i e
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hr := (actual_origin_retained_support_coefficient_spec S i j).1
  have hAdj := t.2.property.1
  let u : ActualOriginPeriodShapeContact S i j := ⟨a,hAdj.1,t.2.property.2⟩
  obtain ⟨b',m,hb',_,hWidth⟩ := actual_origin_period_pair_relative_width Γ P Q p f
    hp hP hQ r a b A hAdj.1 hAdj.2.1 t.2.property.2 hAdj.2.2.1 hAdj.2.2.2
  let v : ActualOriginPeriodShapeContact S i j := ⟨b',hb'⟩
  let c (w : ActualOriginPeriodShapeContact S i j) := (actualOriginPeriodShapeIndex S i j w).map e
  let W : ActualOriginIntrinsicEdgeCode k := .inr (.inl ((c u,c v),(m : ℤ)))
  let R : ActualOriginIntrinsicEdgeCode k := .inr (.inr ())
  have hW : actualOriginIntrinsicEdge W x = b-a := by
    change actualOriginRelativeContact x (c v)-actualOriginRelativeContact x (c u)+((m : ℤ) : ℝ) = _
    rw [actual_origin_shape_coordinates_option,actual_origin_shape_coordinates_option,
      actual_origin_period_shape_index_readout,actual_origin_period_shape_index_readout,Int.cast_natCast]
    exact hWidth.symm
  obtain ⟨g,h,hD,hg,hh,hBase,hG,hH⟩ := actual_origin_normalized_null_triangle_physical_lambdas
    Γ P Q p hp hP r a b hr hAdj.2.2.1 hAdj.1 hAdj.2.1
  let D := 2 / (r * originKleinDecoration Q⁻¹)
  let B := actualOriginDecorationScaleSL (Real.sqrt D) (Real.sqrt_pos.mpr hD).ne' * Q⁻¹
  obtain ⟨_,hB⟩ := actual_origin_shape_cusp_row_retained_apex S i j
  have hB' : actualOriginShapeCuspRow S i j 1 = B := hB
  change actualOriginPhysicalLambda (M g) B = D at hG
  change actualOriginPhysicalLambda (M h) B = D at hH
  have hG' : 0 < actualOriginPhysicalLambda (M g) B := by rwa [hG]
  have hH' : 0 < actualOriginPhysicalLambda (M h) B := by rwa [hH]
  let L : Fin 3 → Fin n := ![i,i,j]
  let G : Fin 3 → Γ := ![g,h,1]
  refine ⟨L,G,D,hD,?_,?_⟩
  · intro l
    fin_cases l
    · change originKleinPole (actualOriginShapeCuspRow S i i g) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal a)
      rw [actual_origin_shape_cusp_row_at_origin]
      exact actual_origin_origin_row_pole_of_nonzero_apex_lambda (M g) Q (Real.sqrt D) (Real.sqrt_pos.mpr hD) a hg hG'
    · change originKleinPole (actualOriginShapeCuspRow S i i h) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal b)
      rw [actual_origin_shape_cusp_row_at_origin]
      exact actual_origin_origin_row_pole_of_nonzero_apex_lambda (M h) Q (Real.sqrt D) (Real.sqrt_pos.mpr hD) b hh hH'
    · change originKleinPole (actualOriginShapeCuspRow S i j 1) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
      rw [actual_origin_shape_cusp_row_pole,actualOriginLabelledCuspRow,inv_one,Subgroup.coe_one,
        mul_one,originKleinPole_eq_actual_ideal_point,inv_inv]
  · have hWPos : 0 < actualOriginIntrinsicEdge W x := by
      rw [hW]
      exact sub_pos.mpr hAdj.2.2.1
    have hBase' : actualOriginPhysicalLambda (actualOriginShapeCuspRow S i i g)
        (actualOriginShapeCuspRow S i i h) = D * actualOriginIntrinsicEdge W x := by
      rw [actual_origin_shape_cusp_row_at_origin,actual_origin_shape_cusp_row_at_origin,hW]
      exact hBase
    have hSpoke₀ : actualOriginPhysicalLambda (actualOriginShapeCuspRow S i i g)
        (actualOriginShapeCuspRow S i j 1) = D * actualOriginIntrinsicEdge R x := by
      rw [actual_origin_shape_cusp_row_at_origin,hB']
      exact hG.trans (mul_one _).symm
    have hSpoke₁ : actualOriginPhysicalLambda (actualOriginShapeCuspRow S i i h)
        (actualOriginShapeCuspRow S i j 1) = D * actualOriginIntrinsicEdge R x := by
      rw [actual_origin_shape_cusp_row_at_origin,hB']
      exact hH.trans (mul_one _).symm
    have hRPos : 0 < actualOriginIntrinsicEdge R x := one_pos
    intro l s hNe
    fin_cases l <;> fin_cases s
    · exact (hNe rfl).elim
    · exact ⟨W,hWPos,hBase'⟩
    · exact ⟨R,hRPos,hSpoke₀⟩
    · exact ⟨W,hWPos,(actual_origin_physical_lambda_comm _ _).trans hBase'⟩
    · exact (hNe rfl).elim
    · exact ⟨R,hRPos,hSpoke₁⟩
    · exact ⟨R,hRPos,(actual_origin_physical_lambda_comm _ _).trans hSpoke₀⟩
    · exact ⟨R,hRPos,(actual_origin_physical_lambda_comm _ _).trans hSpoke₁⟩
    · exact (hNe rfl).elim

/-- The intrinsic angle and width vector gives the actual physical lambda
readouts of every true triangle in the original quotient fan. -/
theorem actual_origin_quotient_shape_witness (e : ActualOriginShapeParameterIndex S i ≃ Fin k)
    (t : ActualOriginQuotientFanCell S i) :
    ActualOriginQuotientShapeWitness S i t (actualOriginShapeCoordinates S i e) := by
  rcases t with t | t
  · exact actual_origin_quotient_positive_shape_witness S i e t
  · exact actual_origin_quotient_retained_shape_witness S i e t

end WP.V5.Brownian.BC
