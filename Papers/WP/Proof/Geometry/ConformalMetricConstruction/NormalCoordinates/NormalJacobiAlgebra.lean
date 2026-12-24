import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicCovectors
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The curvature term in the two-dimensional Jacobi equation for the original
conformal geodesic spray. -/

noncomputable section
set_option autoImplicit false
open Complex
open scoped ComplexConjugate ContDiff Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private def coefficientCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    (ContinuousLinearMap.mul ℝ ℂ I).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ I))

private theorem coefficientCLM_apply (L : ℂ →L[ℝ] ℝ) :
    coefficientCLM L = complexCoefficient L := by
  change (L 1 : ℂ) - I * (L I : ℂ) = (L 1 : ℂ) - (L I : ℂ) * I
  rw [mul_comm I]

private theorem fderiv_coefficient {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (v : ℂ) :
    fderiv ℝ (fun q ↦ complexCoefficient (fderiv ℝ f q)) z v =
      complexCoefficient (fderiv ℝ (fderiv ℝ f) z v) := by
  simp_rw [← coefficientCLM_apply]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v)
    (coefficientCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv

theorem contDiffAt_complexCoefficient_fderiv {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun q ↦ complexCoefficient (fderiv ℝ f q)) z := by
  simp_rw [← coefficientCLM_apply]
  exact coefficientCLM.contDiff.contDiffAt.comp z (hf.fderiv_right (m := ∞) (by simp))

private theorem laplacian_eq_hessian_trace {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    euclideanLaplacian f z = fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z I I := by
  have hEval (v : ℂ) :
      fderiv ℝ (fun q ↦ fderiv ℝ f q v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    let E := ContinuousLinearMap.apply ℝ ℝ v
    have h := (E.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    change fderiv ℝ (fun q ↦ fderiv ℝ f q v) z = E.comp (fderiv ℝ (fderiv ℝ f) z) at h
    rw [h]
    rfl
  exact congrArg₂ (· + ·) (hEval 1) (hEval I)

private theorem linearMap_complex_coordinates (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  nth_rw 1 [hv]
  rw [map_add, map_smul, map_smul]
  rfl

/-- The trace of the real Hessian is exactly the non-holomorphic part of the
derivative of the actual complex coefficient. -/
theorem coefficient_fderiv_rotation_sub {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    let C (q : ℂ) := complexCoefficient (fderiv ℝ f q)
    I * fderiv ℝ C z v - fderiv ℝ C z (I * v) =
      (euclideanLaplacian f z : ℂ) * I * conj v := by
  intro C
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  let H := fderiv ℝ (fderiv ℝ f) z
  have hCoord (a d : ℂ) : H a d = a.re * H 1 d + a.im * H I d :=
    linearMap_complex_coordinates ((ContinuousLinearMap.apply ℝ ℝ d).comp H) a
  have hSym : H 1 I = H I 1 := (hf.isSymmSndFDerivAt (by simp)).eq 1 I
  rw [fderiv_coefficient hD, fderiv_coefficient hD, laplacian_eq_hessian_trace hD]
  change I * complexCoefficient (H v) - complexCoefficient (H (I * v)) =
    ((H 1 1 + H I I : ℝ) : ℂ) * I * conj v
  unfold complexCoefficient
  rw [hCoord v 1, hCoord v I, hCoord (I * v) 1, hCoord (I * v) I, hSym]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- After cancelling the nonzero geodesic velocity, the linearized complex
geodesic equation has the scalar curvature term. -/
theorem scalar_jacobi_of_complex_linearization {f : ℂ → ℝ} {z v : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (hv : v ≠ 0)
    {b b₂ : ℝ}
    (hLinear : let C (q : ℂ) := complexCoefficient (fderiv ℝ f q)
      (b₂ : ℂ) * I * v =
        (b : ℂ) * v ^ 2 * (I * fderiv ℝ C z v - fderiv ℝ C z (I * v))) :
    b₂ = b * ‖v‖ ^ 2 * euclideanLaplacian f z := by
  have hRot := coefficient_fderiv_rotation_sub hf v
  dsimp only at hRot hLinear
  rw [hRot] at hLinear
  have hvNorm : v * conj v = (‖v‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h' : (b₂ : ℂ) * (I * v) =
      ((b * ‖v‖ ^ 2 * euclideanLaplacian f z : ℝ) : ℂ) * (I * v) := by
    rw [← mul_assoc, hLinear]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    calc
      (b : ℂ) * v ^ 2 * ((euclideanLaplacian f z : ℂ) * I * conj v) =
          (b : ℂ) * (v * conj v) * euclideanLaplacian f z * (I * v) := by ring
      _ = (b : ℂ) * (↑‖v‖ ^ 2) * euclideanLaplacian f z * (I * v) := by
        rw [hvNorm, Complex.ofReal_pow]
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ (mul_ne_zero I_ne_zero hv) h')

private theorem laplacian_real_smul (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    euclideanLaplacian (c • f) z = c * euclideanLaplacian f z := by
  have hEval (v : ℂ) : (fun q ↦ fderiv ℝ (c • f) q v) =
      c • (fun q ↦ fderiv ℝ f q v) := by
    rw [fderiv_const_smul_field]
    rfl
  unfold euclideanLaplacian
  rw [hEval 1, hEval I, fderiv_const_smul_field, fderiv_const_smul_field]
  exact (mul_add _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The Laplacian of the original half-logarithmic weight is precisely
minus the original curvature times the original area density. -/
theorem laplacian_halfLogWeight_eq_curvature (i : ℕ) {z : ℂ}
    (hz : z ∈ (A.chart i).target) :
    euclideanLaplacian (halfLogWeight w i) z = -(localCurvature w i z) * w.weight i z := by
  have hFun : halfLogWeight w i = (2 : ℝ)⁻¹ • (fun q ↦ Real.log (w.weight i q)) := by
    funext q
    exact div_eq_inv_mul _ _
  rw [hFun, laplacian_real_smul, localCurvature]
  field_simp [(w.positive i z hz).ne']

/-- The scalar normal Jacobi equation for a unit-speed geodesic in the
literal original conformal chart. -/
theorem scalar_jacobi_of_original_linearization (i : ℕ) {z v : ℂ}
    (hz : z ∈ (A.chart i).target) (hw : SmoothWeight M w)
    (hUnit : w.weight i z * ‖v‖ ^ 2 = 1) {b b₂ : ℝ}
    (hLinear : let C (q : ℂ) := complexCoefficient (fderiv ℝ (halfLogWeight w i) q)
      (b₂ : ℂ) * I * v =
        (b : ℂ) * v ^ 2 * (I * fderiv ℝ C z v - fderiv ℝ C z (I * v))) :
    b₂ + localCurvature w i z * b = 0 := by
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hUnit
  have hW := (hw i z hz).contDiffAt ((A.chart i).open_target.mem_nhds hz)
  have hPhi : ContDiffAt ℝ ∞ (halfLogWeight w i) z := by
    exact (hW.log (w.positive i z hz).ne').div_const 2
  have hb := scalar_jacobi_of_complex_linearization hPhi hv hLinear
  rw [hb, laplacian_halfLogWeight_eq_curvature w i hz]
  calc
    b * ‖v‖ ^ 2 * (-localCurvature w i z * w.weight i z) + localCurvature w i z * b =
        localCurvature w i z * b * (1 - w.weight i z * ‖v‖ ^ 2) := by ring
    _ = 0 := by rw [hUnit, sub_self, mul_zero]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
