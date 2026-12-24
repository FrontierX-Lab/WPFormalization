import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicLambdaRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedFanPairing

/-! All triangles read the same actual decoration at a shared ideal
corner, including the one retained apex normalization per cusp label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

/-- The retained normalization is one positive scale per actual cusp label. -/
def actualOriginShapeCuspScale (j : Fin n) : ℝ :=
  if h : j = i then 1 else
    Real.sqrt (2 / (actualOriginRetainedSupportCoefficient S i ⟨j,h⟩ *
      originKleinDecoration (S.atlas.scaling (S.labels j))⁻¹))

/-- The original physical decoration scales are all positive. -/
theorem actual_origin_shape_cusp_scale_pos (j : Fin n) : 0 < actualOriginShapeCuspScale S i j := by
  unfold actualOriginShapeCuspScale
  split_ifs with h
  · exact one_pos
  · apply Real.sqrt_pos.mpr
    have hr := (actual_origin_retained_support_coefficient_spec S i ⟨j,h⟩).1
    exact div_pos (by norm_num) (mul_pos hr (originKleinDecoration_pos _))

/-- The original rescaling retains the same ideal direction. -/
theorem actual_origin_decoration_scale_pole (M : SL(2, ℝ)) (s : ℝ) (hs : 0 < s) :
    originKleinPole (actualOriginDecorationScaleSL s hs.ne' * M) = originKleinPole M := by
  have h (j : Fin 2) : (actualOriginDecorationScaleSL s hs.ne' * M) 1 j = s * M 1 j := by
    simp [actualOriginDecorationScaleSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two]
  unfold originKleinPole
  simp only [h]
  apply Complex.ext
  · simp only
    rw [show -2 * (s * M 1 0) * (s * M 1 1) = s^2 * (-2*M 1 0*M 1 1) by ring,
      show (s * M 1 0)^2 + (s * M 1 1)^2 = s^2 * ((M 1 0)^2+(M 1 1)^2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]
  · simp only
    rw [show (s * M 1 1)^2 - (s * M 1 0)^2 = s^2 * ((M 1 1)^2-(M 1 0)^2) by ring,
      show (s * M 1 0)^2 + (s * M 1 1)^2 = s^2 * ((M 1 0)^2+(M 1 1)^2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

/-- The actual decorated lift of one true labelled cusp, in the common shape normalization. -/
def actualOriginShapeCuspRow (j : Fin n) (g : Γ) : SL(2, ℝ) :=
  actualOriginDecorationScaleSL (actualOriginShapeCuspScale S i j)
    (actual_origin_shape_cusp_scale_pos S i j).ne' * actualOriginLabelledCuspRow S j g

/-- The original normalized physical decoration has the original lifted cusp pole. -/
theorem actual_origin_shape_cusp_row_pole (j : Fin n) (g : Γ) :
    originKleinPole (actualOriginShapeCuspRow S i j g) =
      originKleinPole (actualOriginLabelledCuspRow S j g) :=
  actual_origin_decoration_scale_pole _ _ (actual_origin_shape_cusp_scale_pos S i j)

/-- The same cusp shape row at a different lift is right-composed by the
actual inverse deck motion. -/
theorem actual_origin_shape_cusp_row_deck (j : Fin n) (g d : Γ) :
    actualOriginShapeCuspRow S i j (d*g) = actualOriginShapeCuspRow S i j g * (d : SL(2, ℝ))⁻¹ := by
  simp only [actualOriginShapeCuspRow,actualOriginLabelledCuspRow,mul_inv_rev,Subgroup.coe_mul,
    Subgroup.coe_inv,mul_assoc]

/-- The same labelled normalized cusp pole gives the same physical
lambda against any other row. -/
theorem actual_origin_shape_lambda_eq_of_shared_cusp (j k : Fin n) (g h : Γ)
    (hPole : originKleinPole (actualOriginShapeCuspRow S i j g) =
      originKleinPole (actualOriginShapeCuspRow S i k h)) (M : SL(2, ℝ)) :
    actualOriginPhysicalLambda (actualOriginShapeCuspRow S i j g) M =
      actualOriginPhysicalLambda (actualOriginShapeCuspRow S i k h) M := by
  rw [actual_origin_shape_cusp_row_pole,actual_origin_shape_cusp_row_pole] at hPole
  have hjk := (actual_origin_shared_cusp_decoration S j k g h hPole).1
  subst k
  unfold actualOriginShapeCuspRow
  rw [actual_origin_physical_lambda_left_scale,actual_origin_physical_lambda_left_scale,
    actual_origin_physical_lambda_eq_of_shared_cusp S j j g h hPole] <;>
    exact actual_origin_shape_cusp_scale_pos S i j

private theorem actual_origin_quotient_shape_cusp_row_exists (t : ActualOriginQuotientFanCell S i)
    (j : Fin 3) : ∃ (l : Fin n) (g : Γ),
      originKleinPole (actualOriginShapeCuspRow S i l g) =
        actualOriginQuotientFanVertex S i t j := by
  obtain ⟨l,g,h⟩ := actual_origin_quotient_fan_vertex_is_labelled S i t j
  refine ⟨l,g,?_⟩
  rw [actual_origin_shape_cusp_row_pole,actualOriginLabelledCuspRow,
    originKleinPole_eq_actual_ideal_point,mul_inv_rev,Subgroup.coe_inv,inv_inv,inv_inv,h]

/-- Every lifted vertex is the actual deck translate of its original
quotient vertex, in the true cyclic order. -/
theorem actual_origin_lifted_fan_vertex_eq_deck (t : ActualOriginQuotientFanCell S i) (g : Γ)
    (j : Fin 3) : actualOriginLiftedFanVertex S i (t,g) j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
        (actualOriginQuotientFanVertex S i t j) := by
  let A := (g : SL(2, ℝ))
  let Q := actualOriginQuotientFanFrame S i t
  let a := (actualOriginQuotientFanPair S i t).1
  let b := (actualOriginQuotientFanPair S i t).2
  unfold actualOriginLiftedFanVertex actualOriginLiftedFanFrame actualOriginQuotientFanVertex
  fin_cases j
  · exact slKleinAction_mul_closed A Q (show finiteKleinIdeal a ∈ closedBall 0 1 by
      simpa using (finiteKleinIdeal_norm a).le)
  · exact slKleinAction_mul_closed A Q (show finiteKleinIdeal b ∈ closedBall 0 1 by
      simpa using (finiteKleinIdeal_norm b).le)
  · exact slKleinAction_mul_closed A Q (show Complex.I ∈ closedBall 0 1 by simp)

/-- Every true corner of every actual lift admits the same normalized cusp
row from the original labelled atlas. -/
theorem actual_origin_lifted_shape_cusp_row_exists (t : ActualOriginLiftedFanCell S i)
    (j : Fin 3) : ∃ (l : Fin n) (g : Γ),
      originKleinPole (actualOriginShapeCuspRow S i l g) = actualOriginLiftedFanVertex S i t j := by
  obtain ⟨l,g,h⟩ := actual_origin_quotient_shape_cusp_row_exists S i t.1 j
  refine ⟨l,t.2*g,?_⟩
  rw [actual_origin_shape_cusp_row_deck,originKleinPole_precompose,h]
  exact (actual_origin_lifted_fan_vertex_eq_deck S i t.1 t.2 j).symm

/-- The chosen origin rows retain exactly their original width-one normalization. -/
theorem actual_origin_shape_cusp_row_at_origin (g : Γ) :
    actualOriginShapeCuspRow S i i g = actualOriginLabelledCuspRow S i g := by
  have hOne : actualOriginShapeCuspScale S i i = 1 := by simp [actualOriginShapeCuspScale]
  have hScale : actualOriginDecorationScaleSL (actualOriginShapeCuspScale S i i)
      (actual_origin_shape_cusp_scale_pos S i i).ne' = 1 := by
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [actualOriginDecorationScaleSL,hOne,Matrix.SpecialLinearGroup.coe_one]
  unfold actualOriginShapeCuspRow
  rw [hScale,one_mul]

/-- The retained triangle's true apex uses precisely its original cusp scale. -/
theorem actual_origin_shape_cusp_row_retained_apex (j : {j : Fin n // j ≠ i}) :
    let Q := S.atlas.scaling (S.labels j)
    let D := 2 / (actualOriginRetainedSupportCoefficient S i j * originKleinDecoration Q⁻¹)
    ∃ hD : 0 < D, actualOriginShapeCuspRow S i j 1 =
      actualOriginDecorationScaleSL (Real.sqrt D) (Real.sqrt_pos.mpr hD).ne' * Q⁻¹ := by
  intro Q D
  have hD : 0 < D := div_pos (by norm_num) (mul_pos
    (actual_origin_retained_support_coefficient_spec S i j).1 (originKleinDecoration_pos _))
  refine ⟨hD,?_⟩
  have hScale : actualOriginShapeCuspScale S i j = Real.sqrt D := by
    simp only [actualOriginShapeCuspScale,dite_eq_right j.property,D,Q]
  have hRow : actualOriginLabelledCuspRow S j 1 = Q⁻¹ := by
    simp only [actualOriginLabelledCuspRow,inv_one,Subgroup.coe_one,mul_one,Q]
  unfold actualOriginShapeCuspRow
  rw [hRow]
  congr 1
  apply Subtype.ext
  simp only [actualOriginDecorationScaleSL,hScale]

end WP.V5.Brownian.BC
