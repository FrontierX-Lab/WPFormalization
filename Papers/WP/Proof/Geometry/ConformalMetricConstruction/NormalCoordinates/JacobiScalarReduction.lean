import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalJacobiVariation
import Mathlib.Analysis.Complex.RealDeriv

/-! Scalar reduction of the actual two-dimensional complex geodesic linearization. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function
open scoped ContDiff Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem hasDerivAt_normal_factor {b : ℝ → ℝ} {V : ℝ → ℂ}
    {t b₁ : ℝ} {V₁ : ℂ} (hb : HasDerivAt b b₁ t) (hV : HasDerivAt V V₁ t) :
    HasDerivAt (fun a ↦ (b a : ℂ) * I * V a)
      ((b₁ : ℂ) * I * V t + (b t : ℂ) * I * V₁) t :=
  (hb.ofReal_comp.mul_const I).fun_mul hV

set_option maxHeartbeats 900000 in
-- Real and complex derivatives are kept over the same real time variable.
/-- A transverse field of the form (b,iV) in a conformal chart satisfies
the scalar Jacobi equation of the exact real Hessian of the half-log weight. -/
theorem hasDerivAt_scalarJacobi_of_normal_factor
    {φ : ℂ → ℝ} {z V J J₁ : ℝ → ℂ} {b : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ (z t)) (hb : ContDiffAt ℝ ∞ b t)
    (hVnonzero : V t ≠ 0) (hZ : HasDerivAt z (V t) t)
    (hLocal : let C (q : ℂ) := complexCoefficient (fderiv ℝ φ q)
      ∀ᶠ a in 𝓝 t, HasDerivAt V (-(V a ^ 2) * C (z a)) a ∧
        HasDerivAt J (J₁ a) a ∧ J a = (b a : ℂ) * I * V a)
    (hJ₁ : let C (q : ℂ) := complexCoefficient (fderiv ℝ φ q)
      HasDerivAt J₁ (-(2 * V t * J₁ t * C (z t)) -
        V t ^ 2 * fderiv ℝ C (z t) (J t)) t) :
    HasDerivAt (deriv b) (b t * ‖V t‖ ^ 2 * euclideanLaplacian φ (z t)) t := by
  let C (q : ℂ) := complexCoefficient (fderiv ℝ φ q)
  let A (a : ℝ) := -(V a ^ 2) * C (z a)
  let B := deriv b
  have hLocal' : ∀ᶠ a in 𝓝 t, HasDerivAt V (A a) a ∧ HasDerivAt J (J₁ a) a ∧
      J a = (b a : ℂ) * I * V a := hLocal
  have hV : HasDerivAt V (A t) t := hLocal'.self_of_nhds.1
  have hContB : ContDiffAt ℝ 1 B t := by
    simpa only [B, fderiv_apply_one_eq_deriv] using
      (hb.fderiv_right (m := 1) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hB' : HasDerivAt B (deriv B t) t := (hContB.differentiableAt (by simp)).hasDerivAt
  have hB : HasDerivAt b (B t) t := (hb.differentiableAt (by simp)).hasDerivAt
  have hC : DifferentiableAt ℝ C (z t) :=
    (contDiffAt_complexCoefficient_fderiv hφ).differentiableAt (by simp)
  have hCZ : HasDerivAt (fun a ↦ C (z a)) (fderiv ℝ C (z t) (V t)) t := by
    change HasDerivAt (C ∘ z) (fderiv ℝ C (z t) (V t)) t
    exact hC.hasFDerivAt.comp_hasDerivAt t hZ
  let A₁ := -(2 * V t * A t * C (z t)) - V t ^ 2 * fderiv ℝ C (z t) (V t)
  have hA : HasDerivAt A A₁ t := by
    have h := ((hV.fun_pow 2).neg).fun_mul hCZ
    convert h using 1
    simp only [A₁, Pi.neg_apply]
    ring
  have hFirst : J₁ =ᶠ[𝓝 t] (fun a ↦ (B a : ℂ) * I * V a + (b a : ℂ) * I * A a) := by
    have hNear : ∀ᶠ a in 𝓝 t, ContDiffAt ℝ 1 b a :=
      (hb.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have hEq : J =ᶠ[𝓝 t] (fun a ↦ (b a : ℂ) * I * V a) :=
      hLocal'.mono fun _ h ↦ h.2.2
    filter_upwards [hLocal', hEq.eventuallyEq_nhds, hNear] with a ha he hba
    have hDer : HasDerivAt b (B a) a := (hba.differentiableAt (by simp)).hasDerivAt
    exact ha.2.1.unique ((hasDerivAt_normal_factor hDer ha.1).congr_of_eventuallyEq he)
  have hSecond := ((hasDerivAt_normal_factor hB' hV).fun_add
    (hasDerivAt_normal_factor hB hA)).congr_of_eventuallyEq hFirst
  have hSlope := hSecond.unique hJ₁
  have hJ : J t = (b t : ℂ) * I * V t := hLocal'.self_of_nhds.2.2
  have hDCJ : fderiv ℝ C (z t) (J t) = (b t : ℂ) * fderiv ℝ C (z t) (I * V t) := by
    rw [hJ, mul_assoc, ← Complex.real_smul, map_smul, Complex.real_smul]
  change
    (↑(deriv B t) * I * V t + ↑(B t) * I * A t) +
      (↑(B t) * I * A t + ↑(b t) * I * A₁) =
        -(2 * V t * J₁ t * C (z t)) - V t ^ 2 * fderiv ℝ C (z t) (J t) at hSlope
  rw [hFirst.self_of_nhds, hDCJ] at hSlope
  have hScalar : (↑(deriv B t) : ℂ) * I * V t =
      (b t : ℂ) * V t ^ 2 *
        (I * fderiv ℝ C (z t) (V t) - fderiv ℝ C (z t) (I * V t)) := by
    dsimp only [A, A₁] at hSlope
    linear_combination hSlope
  have hValue := scalar_jacobi_of_complex_linearization hφ hVnonzero hScalar
  change HasDerivAt B (b t * ‖V t‖ ^ 2 * euclideanLaplacian φ (z t)) t
  rwa [← hValue]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
