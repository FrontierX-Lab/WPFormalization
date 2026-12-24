import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericValence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The cyclic log-lambda expression on the original physical
triangulation reduces to the two original log ratios of each cubic,
while equal radial incidences give zero at retained cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

/-- The three normalized original lambdas of a retained folded triangle
have the same positive value on the generic width-one locus. -/
theorem actual_origin_folded_null_lambdas_eq
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i) :
    let j := t.1
    let Q := S.atlas.scaling (S.labels j)
    let P := S.atlas.scaling (S.labels i)
    let r := actualOriginRetainedSupportCoefficient S i j
    let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
    let D := 2 / (r * originKleinDecoration Q⁻¹)
    ∃ (g f : Γ) (hD : 0 < D),
      let A := actualOriginDecorationScaleSL (Real.sqrt D) (Real.sqrt_pos.mpr hD).ne' * Q⁻¹
      t.2.val.1 = -((M g * Q) 1 1 / (M g * Q) 1 0) ∧
      t.2.val.2 = -((M f * Q) 1 1 / (M f * Q) 1 0) ∧
      actualOriginPhysicalLambda (M g) (M f) = D ∧
      actualOriginPhysicalLambda (M g) A = D ∧ actualOriginPhysicalLambda (M f) A = D := by
  intro j Q P r M D
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hr := (actual_origin_retained_support_coefficient_spec S i j).1
  have hAdj := t.2.property.1
  obtain ⟨g,f,hD,hA,hB,hBase,hg,hf⟩ :=
    actual_origin_normalized_null_triangle_physical_lambdas Γ P Q p hp hP r _ _
      hr hAdj.2.2.1 hAdj.1 hAdj.2.1
  have hWidth : t.2.val.2 - t.2.val.1 = 1 := by
    linarith only [actual_origin_retained_fan_pair_width_one S i h t]
  refine ⟨g,f,hD,hA,hB,?_,hg,hf⟩
  rw [hBase,hWidth,mul_one]

/-- The cyclic alternating log-lambda expression of one ordered triangle. -/
def actualOriginCyclicLogLambdaPair (u v : Fin 3 → ℝ) : ℝ :=
  -2 * ((u 0 * v 1 - u 1 * v 0) + (u 1 * v 2 - u 2 * v 1) +
    (u 2 * v 0 - u 0 * v 2))

/-- The true cyclic expression cancels the common scale and reads the
two log-ratio differentials of the cubic. -/
theorem actual_origin_log_lambda_cubic_pair (u v : Fin 3 → ℝ) :
    actualOriginCyclicLogLambdaPair u v =
      -2 * ((u 1 - u 0) * (v 2 - v 0) - (u 2 - u 0) * (v 1 - v 0)) := by
  unfold actualOriginCyclicLogLambdaPair
  ring

/-- The cyclic expression vanishes on folded cusp triangles whose two
radial sides are the same original side. -/
theorem actual_origin_log_lambda_folded_pair (u v : Fin 3 → ℝ)
    (hu : u 1 = u 2) (hv : v 1 = v 2) : actualOriginCyclicLogLambdaPair u v = 0 := by
  rw [actual_origin_log_lambda_cubic_pair,hu,hv,mul_comm]
  ring

/-- In log-ratio coordinates the cyclic expression has the same
two-by-two alternating block at each original positive tile. -/
def actualOriginLogLambdaMatrix (κ : Type*) [DecidableEq κ] :
    Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ :=
  Matrix.blockDiagonal (fun _ : κ => (!![0,-2;2,0] : Matrix (Fin 2) (Fin 2) ℝ))

/-- The absolute volume coefficient of the cubic blocks is two for each
actual positive tile. -/
theorem actual_origin_log_lambda_matrix_volume (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Real.sqrt (actualOriginLogLambdaMatrix κ).det = (2 : ℝ)^Fintype.card κ := by
  have hDet : (!![0,-2;2,0] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
    norm_num [Matrix.det_fin_two]
  rw [actualOriginLogLambdaMatrix,Matrix.det_blockDiagonal]
  simp only [hDet,Finset.prod_const,Finset.card_univ]
  rw [show (4 : ℝ) = 2 * 2 by norm_num,mul_pow,←pow_two,Real.sqrt_sq (by positivity)]

end WP.V5.Brownian.BC
