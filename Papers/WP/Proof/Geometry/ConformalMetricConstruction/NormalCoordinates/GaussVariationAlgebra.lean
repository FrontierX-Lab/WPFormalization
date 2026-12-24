import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicCovectors
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The weighted pairing identity for variations of the original conformal geodesic equation. -/

noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem real_localGradient_inner (f : ℂ → ℝ) (q v : ℂ) :
    ⟪localGradient f q, v⟫_ℝ = fderiv ℝ f q v := by
  let L := fderiv ℝ f q
  have hL : conj (localGradient f q) = complexCoefficient L := by
    simp [localGradient, complexCoefficient, L, sub_eq_add_neg]
  rw [Complex.inner, hL, mul_comm]
  exact complexCoefficient_real_pair L v

private theorem log_half_derivative (i : ℕ) {q v : ℂ}
    (hw : DifferentiableAt ℝ (w.weight i) q) (hW : 0 < w.weight i q) :
    fderiv ℝ (halfLogWeight w i) q v = fderiv ℝ (w.weight i) q v / (2 * w.weight i q) := by
  let L : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hLog := hw.hasFDerivAt.log hW.ne'
  have hL := L.hasFDerivAt.comp q hLog
  have hFun : halfLogWeight w i = L ∘ fun x ↦ Real.log (w.weight i x) := by
    funext x
    simp [halfLogWeight, L, div_eq_mul_inv, mul_comm]
  rw [hFun, hL.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, L]
  field_simp [hW.ne']

/-- The derivative of the weighted velocity-variation pairing equals half the
variation of the squared physical speed, for the actual chart acceleration. -/
theorem hasDerivAt_gauss_variation_pair (i : ℕ) {z v j : ℝ → ℂ} {t : ℝ} {u : ℂ}
    (hZ : HasDerivAt z (v t) t)
    (hV : HasDerivAt v (geodesicAcceleration w i (z t) (v t)) t)
    (hJ : HasDerivAt j u t) (hW : DifferentiableAt ℝ (w.weight i) (z t))
    (hPos : 0 < w.weight i (z t)) :
    HasDerivAt (fun s ↦ w.weight i (z s) * ⟪v s, j s⟫_ℝ)
      ((fderiv ℝ (w.weight i) (z t) (j t) * ‖v t‖ ^ 2 +
        2 * w.weight i (z t) * ⟪v t, u⟫_ℝ) / 2) t := by
  let q := z t
  let a := v t
  let b := j t
  let m := w.weight i q
  let D := fderiv ℝ (w.weight i) q
  let L := fderiv ℝ (halfLogWeight w i) q
  have hAcc : ⟪geodesicAcceleration w i q a, b⟫_ℝ =
      ‖a‖ ^ 2 * L b - (2 * L a) * ⟪a, b⟫_ℝ := by
    unfold geodesicAcceleration
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_localGradient_inner]
  have hHalf (d : ℂ) : L d = D d / (2 * m) := log_half_derivative w i hW hPos
  have hP := (hW.hasFDerivAt.comp_hasDerivAt t hZ).mul (HasDerivAt.inner ℝ hV hJ)
  change HasDerivAt (fun s ↦ w.weight i (z s) * ⟪v s, j s⟫_ℝ)
    (D a * ⟪a, b⟫_ℝ + m * (⟪a, u⟫_ℝ + ⟪geodesicAcceleration w i q a, b⟫_ℝ)) t at hP
  rw [hAcc, hHalf, hHalf] at hP
  have hn : m ≠ 0 := hPos.ne'
  convert hP using 1
  change (D b * ‖a‖ ^ 2 + 2 * m * ⟪a, u⟫_ℝ) / 2 =
    D a * ⟪a, b⟫_ℝ + m * (⟪a, u⟫_ℝ + (‖a‖ ^ 2 * (D b / (2 * m)) -
      (2 * (D a / (2 * m))) * ⟪a, b⟫_ℝ))
  field_simp [hn]
  ring

end WP.V5.Geometry.ConformalNormal.MetricConstruction
