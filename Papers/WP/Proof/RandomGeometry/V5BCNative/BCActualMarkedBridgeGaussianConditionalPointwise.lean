import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianConditionalTests
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCBridgeWeightedWeakConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! The Gaussian bridge readout at every physical endpoint, from full-support continuity. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Pair := ℝ × ℝ
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem density_pos (d : Pair) : 0 < actualMarkedBridgeGaussianDensity d := by
  unfold actualMarkedBridgeGaussianDensity
  positivity [actualBCMarkedCovarianceDeterminant_pos]

private theorem coordinateDensityMeasurable :
    Measurable (fun d => ENNReal.ofReal (actualMarkedBridgeGaussianDensity d)) := by
  apply Measurable.ennreal_ofReal
  unfold actualMarkedBridgeGaussianDensity
  fun_prop

private theorem continuous_weighted_test {r : ℕ} (w : Fin r → ℝ) (s : ℝ) (f : Blocks r →ᵇ ℝ) :
    Continuous (fun d => ∫ x, actualMarkedBridgeGaussianMultiblockTest
      (actualMarkedBridgeGaussianPhysicalParameters w s d) f x
      ∂(actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r))) := by
  rw [continuous_iff_seqContinuous]
  intro x d hd
  let p := actualMarkedBridgeGaussianPhysicalParameters w s
  have hp : Continuous p := by unfold p actualMarkedBridgeGaussianPhysicalParameters; fun_prop
  have h := hp.continuousAt.tendsto.comp hd
  obtain ⟨C, hC, hBound⟩ := actualMarkedBridgeGaussianMultiblockTest_eventually_bounded h f
  apply WP.V5.Brownian.BC.integral_varying_bounded_continuous_tendsto tendsto_const_nhds
    (actualMarkedBridgeGaussianMultiblockTest (p d) f)
    (fun i => actualMarkedBridgeGaussianMultiblockTest (p (x i)) f)
    (fun i => (actualMarkedBridgeGaussianMultiblockTest (p (x i)) f).continuous.measurable)
    C hC hBound
  exact fun K hK => actualMarkedBridgeGaussianMultiblockTest_tendstoUniformlyOn h f K hK

private theorem continuous_shifted_test {r : ℕ} (w : Fin r → ℝ) (s : ℝ) (f : Blocks r →ᵇ ℝ) :
    Continuous (fun d => ∫ x, f (actualMarkedBridgeGaussianShift w x d)
      ∂actualMarkedBridgeGaussianResidualMeasure w s) := by
  let ξ := actualMarkedBridgeGaussianResidualMeasure w s
  let : IsProbabilityMeasure ξ := by
    unfold ξ actualMarkedBridgeGaussianResidualMeasure
    infer_instance
  let ξP : ProbabilityMeasure (Blocks r) := ⟨ξ, inferInstance⟩
  have hShift := continuous_actualMarkedBridgeGaussianShift w
  have hP : Continuous (fun d : Pair => (ξP.prod (diracProba d)).map
      (Function.uncurry (actualMarkedBridgeGaussianShift w))) :=
    (ProbabilityMeasure.continuous_map hShift).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_diracProba))
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hP
  convert h using 1
  funext d
  change _ = ∫ x, f x ∂((ξ.prod (Measure.dirac d)).map
    (Function.uncurry (actualMarkedBridgeGaussianShift w)))
  rw [Measure.prod_dirac, Measure.map_map hShift.measurable measurable_prodMk_right]
  have hS : Continuous (actualMarkedBridgeGaussianShift w · d) :=
    hShift.comp (continuous_id.prodMk continuous_const)
  exact (integral_map hS.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

private theorem positive_weight {r : ℕ} (w : Fin r → ℝ) (s : ℝ) (d : Pair)
    (x : Blocks r) :
    0 ≤ actualMarkedBridgeGaussianMultiblockWeight
      (actualMarkedBridgeGaussianPhysicalParameters w s d) x := by
  have h := actualMarkedBridgeGaussianPhysicalWeight_mul_density w s x d
  exact nonneg_of_mul_nonneg_right (h.symm ▸ mul_nonneg (by positivity) (density_pos _).le)
    (density_pos d)

private theorem test_factor {r : ℕ} (p : MarkedBridgeMultiblockParameters r)
    (f : Blocks r →ᵇ ℝ) (x : Blocks r) :
    actualMarkedBridgeGaussianMultiblockTest p f x =
      actualMarkedBridgeGaussianMultiblockWeight p x * f x := rfl

/-- The original local-limit weighting gives the actual shifted Gaussian bridge expectation at
every physical endpoint, including a fixed endpoint with zero individual Gaussian mass. -/
theorem actualMarkedBridgeGaussianConditional_expectation_of_nonneg {r : ℕ}
    (w : Fin r → ℝ) {s : ℝ} (hs : 0 < s) (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1)
    (f : Blocks r →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (d : Pair) :
    (∫ x, f x ∂actualMarkedBridgeGaussianMultiblockMeasure
        (actualMarkedBridgeGaussianPhysicalParameters w s d)) =
      ∫ x, f (actualMarkedBridgeGaussianShift w x d)
        ∂actualMarkedBridgeGaussianResidualMeasure w s := by
  let μ : Measure (Blocks r) := actualMarkedBridgeMultiblockGaussianLaw r
  let ξ := actualMarkedBridgeGaussianResidualMeasure w s
  let p := actualMarkedBridgeGaussianPhysicalParameters w s
  let L (y : Pair) := ∫ x, actualMarkedBridgeGaussianMultiblockTest (p y) f x ∂μ
  let R (y : Pair) := ∫ x, f (actualMarkedBridgeGaussianShift w x y) ∂ξ
  have hL : Continuous L := continuous_weighted_test w s f
  have hR : Continuous R := continuous_shifted_test w s f
  have hRnonneg (y : Pair) : 0 ≤ R y := integral_nonneg fun x => hf _
  have hLnonneg (y : Pair) : 0 ≤ L y := integral_nonneg
    (fun x => test_factor (p y) f x ▸ mul_nonneg (positive_weight w s y x) (hf x))
  have hA := actualMarkedBridgeGaussianConditional_lintegral_ae w hs hW
    (fun x => ENNReal.ofReal (f x)) f.continuous.measurable.ennreal_ofReal
  let : IsProbabilityMeasure ξ := by
    unfold ξ actualMarkedBridgeGaussianResidualMeasure
    infer_instance
  have hEq : L =ᵐ[(volume : Measure Pair)] R := by
    have hκ : (volume : Measure Pair) ≪ actualMarkedBridgeGaussianCoordinateMeasure :=
      withDensity_absolutelyContinuous' coordinateDensityMeasurable.aemeasurable
        (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (density_pos y)).ne')
    filter_upwards [hκ.ae_eq hA] with y hy
    let F := actualMarkedBridgeGaussianMultiblockTest (p y) f
    have hFi : Integrable F μ := Integrable.of_bound
      F.continuous.measurable.aestronglyMeasurable ‖F‖ (Eventually.of_forall F.norm_coe_le_norm)
    have hF₀ : ∀ x : Blocks r, 0 ≤ F x := fun x =>
      test_factor (p y) f x ▸ mul_nonneg (positive_weight w s y x) (hf x)
    have hS : Continuous (actualMarkedBridgeGaussianShift w · y) :=
      (continuous_actualMarkedBridgeGaussianShift w).comp
        (continuous_id.prodMk continuous_const)
    have hGi : Integrable (fun x => f (actualMarkedBridgeGaussianShift w x y)) ξ :=
      Integrable.of_bound (f.continuous.comp hS).measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x => f.norm_coe_le_norm _)
    have hLeft : ENNReal.ofReal (L y) =
        ∫⁻ x, ENNReal.ofReal (actualMarkedBridgeGaussianMultiblockWeight (p y) x) *
          ENNReal.ofReal (f x) ∂μ := by
      exact (ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF₀)).trans
        (lintegral_congr fun x => by
          rw [test_factor (p y), ENNReal.ofReal_mul (positive_weight w s y x)])
    have hRight : ENNReal.ofReal (R y) =
        ∫⁻ x, ENNReal.ofReal (f (actualMarkedBridgeGaussianShift w x y)) ∂ξ :=
      ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun x => hf _)
    exact (ENNReal.ofReal_eq_ofReal_iff (hLnonneg y) (hRnonneg y)).1
      (hLeft.trans (hy.trans hRight.symm))
  have hPointwise := Measure.eq_of_ae_eq hEq hL hR
  rw [actualMarkedBridgeGaussianMultiblockMeasure_integral (p d) (inv_nonneg.mpr (sq_nonneg s)) f]
  exact congrFun hPointwise d


/-- The original Gaussian bridge measure is the independent centered bridge translated to
the specified physical endpoint. -/
theorem actualMarkedBridgeGaussianConditional_measure_eq_shift {r : ℕ} (w : Fin r → ℝ)
    {s : ℝ} (hs : 0 < s) (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1) (d : Pair) :
    actualMarkedBridgeGaussianMultiblockMeasure (actualMarkedBridgeGaussianPhysicalParameters
      w s d) =
    (actualMarkedBridgeGaussianResidualMeasure w s).map
      (actualMarkedBridgeGaussianShift w · d) := by
  let μ := actualMarkedBridgeGaussianMultiblockMeasure
    (actualMarkedBridgeGaussianPhysicalParameters w s d)
  let ξ := actualMarkedBridgeGaussianResidualMeasure w s
  let T := (actualMarkedBridgeGaussianShift w · d)
  have hT : Continuous T := (continuous_actualMarkedBridgeGaussianShift w).comp
    (continuous_id.prodMk continuous_const)
  let : IsProbabilityMeasure ξ := by
    unfold ξ actualMarkedBridgeGaussianResidualMeasure
    infer_instance
  have hMass : μ.real univ = 1 := by
    have h := actualMarkedBridgeGaussianConditional_expectation_of_nonneg w hs hW
      (1 : Blocks r →ᵇ ℝ) (fun _ => zero_le_one) d
    change (∫ _ : Blocks r, (1 : ℝ) ∂μ) = ∫ _ : Blocks r, (1 : ℝ) ∂ξ at h
    simpa only [integral_const, smul_eq_mul, mul_one, probReal_univ] using h
  let : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.mpr hMass
  let μF : FiniteMeasure (Blocks r) := ⟨μ, inferInstance⟩
  let νF : FiniteMeasure (Blocks r) := ⟨ξ.map T, inferInstance⟩
  have hEq : μF = νF := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let g := f + BoundedContinuousFunction.const (Blocks r) ‖f‖
    have hg (x : Blocks r) : 0 ≤ g x := by
      change 0 ≤ f x + ‖f‖
      have hF := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at hF
      linarith [neg_abs_le (f x)]
    have h := actualMarkedBridgeGaussianConditional_expectation_of_nonneg w hs hW g hg d
    change (∫ x, g x ∂μ) = ∫ x, g (T x) ∂ξ at h
    rw [← integral_map hT.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable] at h
    change (∫ x, f x + ‖f‖ ∂μ) = ∫ x, f x + ‖f‖ ∂ξ.map T at h
    have hI (ρ : Measure (Blocks r)) [IsFiniteMeasure ρ] : Integrable f ρ :=
      Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall f.norm_coe_le_norm)
    rw [integral_add (hI μ) (integrable_const _),
      integral_add (hI (ξ.map T)) (integrable_const _)] at h
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ξ.map T
    simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul, add_left_inj] using h
  exact congrArg FiniteMeasure.toMeasure hEq

end WP.V5.Brownian.BC.OrdinaryOffspring
