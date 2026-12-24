import Math.Geometry.EuclideanGaussGreen.RotatedBoundaryBound
import Math.Geometry.EuclideanGaussGreen.Integrability
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped ENNReal MeasureTheory ComplexConjugate

namespace WP.Geometry.Classical

/-- The two real components in the orthonormal frame given by the unit complex number. -/
def rotatedReal (a : Circle) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (rotation a).symm.toContinuousLinearEquiv.toContinuousLinearMap

def rotatedImag (a : Circle) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (rotation a).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The sum of the absolute components in that frame. -/
def rotatedComponentSum (a : Circle) (z : ℂ) : ℝ :=
  |rotatedReal a z| + |rotatedImag a z|

/-- The exact two derivatives in the frozen Euclidean divergence. -/
def compactTestDivergence (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im

theorem rotatedComponentSum_smul (a : Circle) (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    rotatedComponentSum a (r • z) = r * rotatedComponentSum a z := by
  simp only [rotatedComponentSum, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr, mul_add]

theorem rotatedComponentSum_continuous (a : Circle) : Continuous (rotatedComponentSum a) :=
  (rotatedReal a).continuous.abs.add (rotatedImag a).continuous.abs

/-- Every value has a frame in which the component sum equals the Euclidean norm.
Zero values use the identity frame. -/
theorem exists_rotatedComponentSum_eq_norm (z : ℂ) :
    ∃ a : Circle, rotatedComponentSum a z = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [hz, rotatedComponentSum]⟩
  let a : Circle := ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩
  have ha : rotation a (‖z‖ : ℂ) = z := by
    rw [rotation_apply]
    change z / (‖z‖ : ℂ) * (‖z‖ : ℂ) = z
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hi : (rotation a).symm z = (‖z‖ : ℂ) := by
    exact (congrArg (rotation a).symm ha.symm).trans (LinearIsometryEquiv.symm_apply_apply _ _)
  refine ⟨a, ?_⟩
  change |((rotation a).symm z).re| + |((rotation a).symm z).im| = ‖z‖
  rw [hi, Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero,
    abs_of_nonneg (norm_nonneg _)]

private def circleI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

/-- Rotating both components and differentiating in their corresponding unit
directions leaves the actual Euclidean divergence invariant. -/
theorem compactTestDivergence_rotated (a : Circle) {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) :
    compactTestDivergence F z =
      fderiv ℝ (rotatedReal a ∘ F) z (a : ℂ) +
      fderiv ℝ (rotatedImag a ∘ F) z ((a : ℂ) * Complex.I) := by
  let D := fderiv ℝ F z
  have hDeriv (P : ℂ →L[ℝ] ℝ) (v : ℂ) : fderiv ℝ (P ∘ F) z v = P (D v) := by
    exact congrArg (fun D' : ℂ →L[ℝ] ℝ => D' v)
      (P.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  rw [hDeriv, hDeriv]
  change (D 1).re + (D Complex.I).im =
    ((rotation a).symm (D (a : ℂ))).re +
      ((rotation a).symm (D ((a : ℂ) * Complex.I))).im
  have hA : (a : ℂ) = (a : ℂ).re • (1 : ℂ) + (a : ℂ).im • Complex.I := by
    apply Complex.ext <;> simp
  have hAI : (a : ℂ) * Complex.I =
      (-(a : ℂ).im) • (1 : ℂ) + (a : ℂ).re • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hD₁ : D (a : ℂ) = (a : ℂ).re • D 1 + (a : ℂ).im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add, ← hA]
  have hD₂ : D ((a : ℂ) * Complex.I) =
      (-(a : ℂ).im) • D 1 + (a : ℂ).re • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add, ← hAI]
  have hNorm : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 :=
    Circle.normSq_coe a
  rw [rotation_symm, rotation_apply, rotation_apply, Circle.coe_inv_eq_conj, hD₁, hD₂]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination -((D 1).re + (D Complex.I).im) * hNorm

private theorem integrable_compactTest_directionalDerivative (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : ℂ) :
    Integrable (fun z => fderiv ℝ φ z v) volume :=
  ((hφ.continuous_fderiv_apply (by norm_num)).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)

/-- The exact divergence of a compact test is bounded by the boundary
integral of its absolute components in any fixed unit frame. -/
theorem abs_integral_divergence_le_rotatedComponentSum
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (a : Circle) :
    |∫ z in E, compactTestDivergence F z| ≤
      ∫ z in frontier E, rotatedComponentSum a (F z) ∂(μH[1] : Measure ℂ) := by
  let U := rotatedReal a ∘ F
  let V := rotatedImag a ∘ F
  have hUs : ContDiff ℝ 1 U := (rotatedReal a).contDiff.comp hF
  have hVs : ContDiff ℝ 1 V := (rotatedImag a).contDiff.comp hF
  have hUc : HasCompactSupport U := hc.comp_left (map_zero (rotatedReal a))
  have hVc : HasCompactSupport V := hc.comp_left (map_zero (rotatedImag a))
  have hIu := (integrable_compactTest_directionalDerivative U hUs hUc (a : ℂ)).integrableOn
    (s := E)
  have hIv := (integrable_compactTest_directionalDerivative V hVs hVc
    ((a : ℂ) * Complex.I)).integrableOn (s := E)
  have hU := abs_integral_unit_derivative_le_frontier a E hE hfront U hUs hUc
  have hV : |∫ z in E, fderiv ℝ V z ((a : ℂ) * Complex.I)| ≤
      ∫ z in frontier E, |V z| ∂(μH[1] : Measure ℂ) := by
    have hDirection : ((a * circleI : Circle) : ℂ) = (a : ℂ) * Complex.I := rfl
    simpa only [hDirection] using
      abs_integral_unit_derivative_le_frontier (a * circleI) E hE hfront V hVs hVc
  have hUfront : IntegrableOn (fun z => |U z|) (frontier E) (μH[1] : Measure ℂ) := by
    simpa only [Real.norm_eq_abs] using
      integrableOn_frontier_compactTest_norm E hfront U hUs.continuous hUc
  have hVfront : IntegrableOn (fun z => |V z|) (frontier E) (μH[1] : Measure ℂ) := by
    simpa only [Real.norm_eq_abs] using
      integrableOn_frontier_compactTest_norm E hfront V hVs.continuous hVc
  have hDiv : compactTestDivergence F = fun z =>
      fderiv ℝ U z (a : ℂ) + fderiv ℝ V z ((a : ℂ) * Complex.I) :=
    funext fun z => compactTestDivergence_rotated a (hF.differentiable (by norm_num) z)
  rw [hDiv, integral_add hIu hIv]
  change _ ≤ ∫ z in frontier E, (|U z| + |V z|) ∂(μH[1] : Measure ℂ)
  rw [integral_add hUfront hVfront]
  exact (abs_add_le _ _).trans (add_le_add hU hV)

theorem integrableOn_frontier_rotatedComponentSum
    (E : Set ℂ) (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (F : ℂ → ℂ) (hF : Continuous F) (hc : HasCompactSupport F) (a : Circle) :
    IntegrableOn (fun z => rotatedComponentSum a (F z)) (frontier E) (μH[1] : Measure ℂ) := by
  change IntegrableOn (fun z => |(rotatedReal a ∘ F) z| + |(rotatedImag a ∘ F) z|)
    (frontier E) (μH[1] : Measure ℂ)
  have hU := integrableOn_frontier_compactTest_norm E hfront (rotatedReal a ∘ F)
    ((rotatedReal a).continuous.comp hF) (hc.comp_left (map_zero (rotatedReal a)))
  have hV := integrableOn_frontier_compactTest_norm E hfront (rotatedImag a ∘ F)
    ((rotatedImag a).continuous.comp hF) (hc.comp_left (map_zero (rotatedImag a)))
  apply Integrable.congr (hU.add hV)
  exact ae_of_all _ fun z => by simp only [Pi.add_apply, Real.norm_eq_abs]

end WP.Geometry.Classical
