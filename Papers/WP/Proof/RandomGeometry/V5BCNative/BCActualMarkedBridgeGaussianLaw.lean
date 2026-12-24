import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The weak limit of the centered two-coordinate endpoint of the original marked word. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology Matrix

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Covariance matrix of the actual two marked offspring coordinates. -/
def actualMarkedBridgeCovariance : Matrix (Fin 2) (Fin 2) ℝ :=
  !![actualBCMarkedProjectionVariance (1, 0), actualBCMarkedCrossCovariance;
    actualBCMarkedCrossCovariance, actualBCMarkedProjectionVariance (0, 1)]

/-- The matrix quadratic form agrees with the exact variance of the original projection. -/
theorem actualMarkedBridgeCovariance_quadratic (t : Fin 2 → ℝ) :
    t ⬝ᵥ (actualMarkedBridgeCovariance *ᵥ t) =
      actualBCMarkedProjectionVariance (t 0, t 1) := by
  rw [actualBCMarkedProjectionVariance_quadratic]
  simp [actualMarkedBridgeCovariance, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The original covariance matrix is positive semidefinite. -/
theorem actualMarkedBridgeCovariance_posSemidef : actualMarkedBridgeCovariance.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro t
    rw [star_trivial, actualMarkedBridgeCovariance_quadratic]
    exact integral_nonneg fun _ => sq_nonneg _

/-- Centered Gaussian law on the two Euclidean coordinates of the original marks. -/
def actualMarkedBridgeGaussianMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 actualMarkedBridgeCovariance

/-- The actual centered and scaled endpoint, represented in Euclidean coordinates. -/
def actualMarkedBridgeEuclideanEndpoint {n : ℕ} (x : Fin n → ℕ × ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let z := actualMarkedBridgeScaledEndpoint n (actualMarkedWordSum x)
  WithLp.toLp 2 ![z.1, z.2]

/-- The normalized endpoint law of the original unconditioned marked word. -/
def actualMarkedBridgeEndpointLaw (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  letI : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  ⟨(actualMarkedWordProbability n).map actualMarkedBridgeEuclideanEndpoint,
    inferInstance⟩

/-- The probability measure of the limiting original endpoint. -/
def actualMarkedBridgeGaussianLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨actualMarkedBridgeGaussianMeasure, inferInstanceAs
    (IsProbabilityMeasure (multivariateGaussian 0 actualMarkedBridgeCovariance))⟩

private theorem endpoint_character_phase (n : ℕ) (z : ℤ × ℤ) (t : EuclideanSpace ℝ (Fin 2)) :
    Complex.exp (↑(inner ℝ (WithLp.toLp 2
      ![(actualMarkedBridgeScaledEndpoint n z).1, (actualMarkedBridgeScaledEndpoint n z).2]) t) *
      Complex.I) =
      integerPairBridgePhase z ((Real.sqrt (n : ℝ))⁻¹ * t 0, (Real.sqrt (n : ℝ))⁻¹ * t 1) *
        Complex.exp (↑(-(n : ℝ) * actualBCMarkedRedMean *
          ((Real.sqrt (n : ℝ))⁻¹ * t 1)) * Complex.I) := by
  unfold integerPairBridgePhase integerBridgePhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_two, actualMarkedBridgeScaledEndpoint]
  ring

/-- The exact finite characteristic function of the original normalized marked endpoint. -/
theorem actualMarkedBridgeEndpointLaw_charFun (n : ℕ) (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (actualMarkedBridgeEndpointLaw n : Measure (EuclideanSpace ℝ (Fin 2))) t =
      (actualBCMarkedCenteredCharacteristic
        ((Real.sqrt (n : ℝ))⁻¹ * t 0, (Real.sqrt (n : ℝ))⁻¹ * t 1)) ^ n := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let u : ℝ × ℝ := ((Real.sqrt (n : ℝ))⁻¹ * t 0, (Real.sqrt (n : ℝ))⁻¹ * t 1)
  change charFun ((actualMarkedWordProbability n).map actualMarkedBridgeEuclideanEndpoint) t =
    (actualBCMarkedCenteredCharacteristic u) ^ n
  rw [charFun_apply, integral_map (measurable_of_countable _).aemeasurable]
  · simp_rw [actualMarkedBridgeEuclideanEndpoint, endpoint_character_phase]
    rw [integral_mul_const, integerPairBridgeCharacteristic_sum_pi]
    unfold actualBCMarkedCenteredCharacteristic actualBCMarkedOffspringCharacteristic
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    unfold u
    push_cast
    ring
  · exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) =>
      Complex.exp (↑(inner ℝ x t) * Complex.I))).aestronglyMeasurable

/-- Joint weak CLT for the original centered arity and red-leaf endpoint. -/
theorem actualMarkedBridgeEndpointLaw_tendsto :
    Tendsto actualMarkedBridgeEndpointLaw atTop (𝓝 actualMarkedBridgeGaussianLaw) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hGauss : charFun (actualMarkedBridgeGaussianLaw : Measure (EuclideanSpace ℝ (Fin 2))) t =
      Complex.exp (-(actualBCMarkedProjectionVariance (t 0, t 1) : ℂ) / 2) := by
    change charFun (multivariateGaussian 0 actualMarkedBridgeCovariance) t = _
    rw [charFun_multivariateGaussian actualMarkedBridgeCovariance_posSemidef,
      actualMarkedBridgeCovariance_quadratic]
    simp [neg_div]
  simpa only [actualMarkedBridgeEndpointLaw_charFun, hGauss] using
    actualBCMarkedCenteredCharacteristic_pow_tendsto (t 0, t 1)

end WP.V5.Brownian.BC.OrdinaryOffspring
