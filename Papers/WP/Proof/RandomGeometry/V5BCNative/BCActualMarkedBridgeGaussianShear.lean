import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw

/-! The original marked Gaussian limit as a linear image of independent normal variables. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)

private abbrev a : ℝ := actualBCMarkedProjectionVariance (1, 0)
private abbrev v : ℝ := actualBCMarkedCovarianceDeterminant / a
private abbrev b : ℝ := actualBCMarkedCrossCovariance / a

private theorem a_pos : 0 < a :=
  actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)

private theorem v_pos : 0 < v := div_pos actualBCMarkedCovarianceDeterminant_pos a_pos

/-- The independent Gaussian arity and residual red fluctuations of the original covariance. -/
def actualMarkedBridgeIndependentGaussian : Measure (ℝ × ℝ) :=
  (gaussianReal 0 a.toNNReal).prod (gaussianReal 0 v.toNNReal)

/-- Make the red fluctuation correlated with arity using the original covariance coefficient. -/
def actualMarkedBridgeGaussianShear (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 + b * x.1)

/-- Pack the two original coordinates into the Hilbert topology used for weak convergence. -/
def actualMarkedBridgePack (x : ℝ × ℝ) : Endpoint :=
  WithLp.toLp 2 ![x.1, x.2]

theorem continuous_actualMarkedBridgePack : Continuous actualMarkedBridgePack := by
  unfold actualMarkedBridgePack
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_actualMarkedBridgeGaussianShear :
    Continuous actualMarkedBridgeGaussianShear := by
  unfold actualMarkedBridgeGaussianShear
  fun_prop

/-- The joint Gaussian weak limit is exactly the original correlated arity-red Gaussian. -/
theorem actualMarkedBridgeGaussianMeasure_eq_map_shear :
    actualMarkedBridgeGaussianMeasure =
      actualMarkedBridgeIndependentGaussian.map
        (actualMarkedBridgePack ∘ actualMarkedBridgeGaussianShear) := by
  have hT := continuous_actualMarkedBridgePack.comp continuous_actualMarkedBridgeGaussianShear
  let μ := gaussianReal 0 a.toNNReal
  let ν := gaussianReal 0 v.toNNReal
  change multivariateGaussian 0 actualMarkedBridgeCovariance =
    (μ.prod ν).map (actualMarkedBridgePack ∘ actualMarkedBridgeGaussianShear)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian actualMarkedBridgeCovariance_posSemidef,
    actualMarkedBridgeCovariance_quadratic, inner_zero_right, Complex.ofReal_zero, zero_mul,
    zero_sub]
  rw [charFun_apply, integral_map hT.measurable.aemeasurable]
  · have hPhase (x : ℝ × ℝ) :
      Complex.exp (↑⟪(actualMarkedBridgePack ∘ actualMarkedBridgeGaussianShear) x, t⟫ * Complex.I) =
        Complex.exp ((x.1 : ℂ) * ((t 0 + b * t 1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((x.2 : ℂ) * (t 1 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp [actualMarkedBridgePack, actualMarkedBridgeGaussianShear, PiLp.inner_apply,
        Fin.sum_univ_two]
      ring
    simp_rw [hPhase]
    rw [integral_prod_mul
      (fun y : ℝ => Complex.exp ((y : ℂ) * ((t 0 + b * t 1 : ℝ) : ℂ) * Complex.I))
      (fun y : ℝ => Complex.exp ((y : ℂ) * (t 1 : ℂ) * Complex.I))]
    have hJ (p : Measure ℝ) (r : ℝ) :
        (∫ y, Complex.exp ((y : ℂ) * (r : ℂ) * Complex.I) ∂p) = charFun p r := by
      simp [charFun_apply, RCLike.inner_apply, mul_comm]
    rw [hJ, hJ]
    unfold μ ν
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal a a_pos.le, Real.coe_toNNReal v v_pos.le]
    rw [actualBCMarkedProjectionVariance_complete_sq]
    push_cast
    ring
  · exact (by fun_prop : Continuous (fun x : Endpoint =>
      Complex.exp (↑⟪x, t⟫ * Complex.I))).aestronglyMeasurable

end WP.V5.Brownian.BC.OrdinaryOffspring
