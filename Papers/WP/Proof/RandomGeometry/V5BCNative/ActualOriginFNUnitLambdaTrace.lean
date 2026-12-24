import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! The literal unit-decorated physical lambda is a smooth trace readout
of its two fixed cusp words, in any physical plane frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)

namespace WP.V5.Brownian.BC

/-- The signed SL trace product removes the independent central signs of
the two literal peripheral lifts. -/
def actualOriginUnitLambdaSquareTrace (A B : SL(2, ℝ)) : ℝ :=
  2 - Matrix.trace A.val * Matrix.trace B.val * Matrix.trace (A * B).val / 4

private theorem trace_product_of_unit_unipotents (C : SL(2, ℝ)) :
    Matrix.trace (unipotent 1 * (C⁻¹ * unipotent 1 * C)).val = 2 - (C 1 0)^2 := by
  have hDet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 :=
    (Matrix.det_fin_two C.val).symm.trans C.det_coe
  have he : Matrix.trace (unipotent 1 * (C⁻¹ * unipotent 1 * C)).val =
      2 * (C 0 0 * C 1 1 - C 0 1 * C 1 0) - (C 1 0)^2 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  rw [he,hDet,mul_one]

/-- The squared physical lambda of two normalized unit cusp rows is
exactly determined by the two signed peripheral words and their product. -/
theorem actual_origin_unit_lambda_square_eq_trace (M N A B : SL(2, ℝ))
    (hA : project M * project A * (project M)⁻¹ = project (unipotent 1))
    (hB : project N * project B * (project N)⁻¹ = project (unipotent 1)) :
    actualOriginPhysicalLambda M N ^ 2 = actualOriginUnitLambdaSquareTrace A B := by
  let U := unipotent 1
  let P := M⁻¹ * U * M
  let Q := N⁻¹ * U * N
  let C := N * M⁻¹
  have hL (X Z : SL(2, ℝ))
      (h : project X * project Z * (project X)⁻¹ = project U) :
      project (X⁻¹ * U * X) = project Z := by
    simp only [map_mul,map_inv,←h]
    group
  have hP := sl2_eq_or_eq_neg_of_projective_eq P A (hL M A hA)
  have hQ := sl2_eq_or_eq_neg_of_projective_eq Q B (hL N B hB)
  have hT (X : SL(2, ℝ)) : Matrix.trace (X⁻¹ * U * X).val = 2 := by
    rw [show X⁻¹*U*X = X⁻¹*U*(X⁻¹)⁻¹ by rw [inv_inv],trace_conjugate]
    norm_num [U,unipotent,Matrix.trace_fin_two]
  have hTrace : Matrix.trace (P * Q).val = 2 - (C 1 0)^2 := by
    rw [←trace_conjugate (P * Q) M]
    rw [show M*(P*Q)*M⁻¹ = U*(C⁻¹*U*C) by dsimp only [P,Q,C]; group]
    exact trace_product_of_unit_unipotents C
  have hC : C 1 0 = -(M 1 0*N 1 1 - M 1 1*N 1 0) := by
    simp [C,Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hValue : actualOriginPhysicalLambda M N ^ 2 = actualOriginUnitLambdaSquareTrace P Q := by
    unfold actualOriginPhysicalLambda actualOriginUnitLambdaSquareTrace
    rw [sq_abs,hT M,hT N,hTrace,hC,neg_sq]
    ring
  rw [hValue]
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP,hQ] <;>
    simp [actualOriginUnitLambdaSquareTrace,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,
      neg_mul,mul_neg]

/-- The signed trace invariant is smooth whenever the two matrix words
are smooth in their entries. -/
theorem contDiffAt_actual_origin_unit_lambda_square_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (A B : E → SL(2, ℝ))
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun t => A t i j) x)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun t => B t i j) x) :
    ContDiffAt ℝ 1 (fun t => actualOriginUnitLambdaSquareTrace (A t) (B t)) x := by
  have hT : ContDiffAt ℝ 1 (fun t => Matrix.trace (A t).val) x := by
    simp only [Matrix.trace_fin_two]
    exact (hA 0 0).add (hA 1 1)
  have hS : ContDiffAt ℝ 1 (fun t => Matrix.trace (B t).val) x := by
    simp only [Matrix.trace_fin_two]
    exact (hB 0 0).add (hB 1 1)
  have hProd (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => (A t*B t) i j) x := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))
  have hTS : ContDiffAt ℝ 1 (fun t => Matrix.trace (A t * B t).val) x := by
    simp only [Matrix.trace_fin_two]
    exact (hProd 0 0).add (hProd 1 1)
  exact contDiffAt_const.sub (((hT.mul hS).mul hTS).div_const 4)

/-- The physical logarithmic lambda is differentiable along a smooth
literal word path even when a genuine cusp lies at axial infinity. -/
theorem actual_origin_unit_log_lambda_contDiffAt_of_words
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (A B M N : E → SL(2, ℝ))
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun t => A t i j) x)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun t => B t i j) x)
    (hNormA : ∀ᶠ t in 𝓝 x,
      project (M t) * project (A t) * (project (M t))⁻¹ = project (unipotent 1))
    (hNormB : ∀ᶠ t in 𝓝 x,
      project (N t) * project (B t) * (project (N t))⁻¹ = project (unipotent 1))
    (hPos : 0 < actualOriginPhysicalLambda (M x) (N x)) :
    ContDiffAt ℝ 1 (fun t => Real.log (actualOriginPhysicalLambda (M t) (N t))) x := by
  let K (t : E) := actualOriginUnitLambdaSquareTrace (A t) (B t)
  have hK : ContDiffAt ℝ 1 K x := contDiffAt_actual_origin_unit_lambda_square_trace x A B hA hB
  have hSq : ∀ᶠ t in 𝓝 x, actualOriginPhysicalLambda (M t) (N t)^2 = K t := by
    filter_upwards [hNormA,hNormB] with t ht hs
    exact actual_origin_unit_lambda_square_eq_trace (M t) (N t) (A t) (B t) ht hs
  have hK₀ : 0 < K x := hSq.self_of_nhds ▸ pow_pos hPos _
  have hL : ContDiffAt ℝ 1 (fun t => Real.log (Real.sqrt (K t))) x :=
    (hK.sqrt hK₀.ne').log (Real.sqrt_pos.mpr hK₀).ne'
  apply hL.congr_of_eventuallyEq
  filter_upwards [hSq] with t ht
  rw [←ht,Real.sqrt_sq (show 0 ≤ actualOriginPhysicalLambda (M t) (N t) from abs_nonneg _)]

end WP.V5.Brownian.BC
