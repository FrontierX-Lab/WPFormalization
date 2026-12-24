import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Compactly supported Stokes on a real model chart in every dimension,
for the actual alternating-map exterior derivative. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Measure Module
open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
private theorem compactDirectionalDerivative_integrable (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ v)

/-- The Bochner integral of the directional derivative of a compactly
supported real `C¹` function is zero on the whole model space. -/
theorem integral_compactDirectionalDerivative_eq_zero (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hDeriv := compactDirectionalDerivative_integrable μ f hf hs v
  have hFun : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa only [one_mul] using hDeriv) (by simpa only [one_mul] using hFun)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => (hf.differentiable one_ne_zero).differentiableAt)
  simpa using h

set_option maxHeartbeats 650000 in
-- Integrate each alternating summand using the same actual Haar measure.
/-- The genuine exterior derivative of a compactly supported `C¹` form
has zero integral in any fixed ordered coordinate frame. In dimension
`n + 1` this is the full real top-degree coefficient. -/
theorem integral_compactExtDeriv_eq_zero {n : ℕ}
    (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (hα : ContDiff ℝ 1 α) (hs : HasCompactSupport α)
    (v : Fin (n + 1) → E) : (∫ x, extDeriv α x v ∂μ) = 0 := by
  let a (i : Fin (n + 1)) : E → ℝ := fun x => α x (i.removeNth v)
  have ha (i : Fin (n + 1)) : ContDiff ℝ 1 (a i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hα
  have hSupp (i : Fin (n + 1)) : HasCompactSupport (a i) :=
    hs.comp_left ((ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).map_zero)
  have hI (i : Fin (n + 1)) : Integrable (fun x => fderiv ℝ (a i) x (v i)) μ :=
    compactDirectionalDerivative_integrable μ (a i) (ha i) (hSupp i) (v i)
  have h0 (i : Fin (n + 1)) : (∫ x, fderiv ℝ (a i) x (v i) ∂μ) = 0 :=
    integral_compactDirectionalDerivative_eq_zero μ (a i) (ha i) (hSupp i) (v i)
  simp_rw [fun x : E =>
    extDeriv_apply ((hα.differentiable one_ne_zero).differentiableAt (x := x)) v]
  rw [integral_finsetSum Finset.univ (fun i _ => (hI i).fun_smul _)]
  apply Finset.sum_eq_zero
  intro i _
  rw [(hI i).integral_smul, h0 i, smul_zero]

/-- The coordinate top-form integral uses the actual standard basis and
Lebesgue measure of the original Euclidean model. -/
def realModelTopIntegral (d : ℕ) (α : (Fin d → ℝ) → (Fin d → ℝ) [⋀^Fin d]→L[ℝ] ℝ) : ℝ :=
  ∫ x, α x (fun i => Pi.single i 1)

/-- Top-degree chart integration vanishes on actual compactly supported
exterior derivatives in every positive dimension. -/
theorem realModelTopIntegral_extDeriv_eq_zero {n : ℕ}
    (α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hα : ContDiff ℝ 1 α) (hs : HasCompactSupport α) :
    realModelTopIntegral (n + 1) (extDeriv α) = 0 :=
  integral_compactExtDeriv_eq_zero volume α hα hs (fun i => Pi.single i 1)

end WP.Geometry.Cohomology
