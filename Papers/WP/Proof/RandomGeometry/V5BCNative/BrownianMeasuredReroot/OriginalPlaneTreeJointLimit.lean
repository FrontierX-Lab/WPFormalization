import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePairAverage
import Batteries.Tactic.OpenPrivate

/-! A single convergence statement for the two original continuous coordinates.
The height and spatial labels keep their common input throughout. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot

open PublishedQuadrangulation PublishedQuadrangulation.Mark PublishedQuadrangulation.OddBridge

open private markBound_tendsto totalBound_tendsto from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadLimit
open private HeadProjection.read HeadProjection.read_char from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadGaussian

private abbrev P := C(I, ℝ)
private abbrev R := C(ℝ, ℝ)

def unitSnakePair (x : R × R) : P × P := (originalNormalizedRadialUnitPath x.1, unitHead x)

theorem continuous_unitSnakePair : Continuous unitSnakePair := by
  have h : Continuous (fun x : R × R => x.1.restrict (Set.Icc (0 : ℝ) 1)) :=
    (ContinuousMap.continuous_restrict _).comp continuous_fst
  exact h.prodMk continuous_unitHead

def unitSnakePairLaw : ProbabilityMeasure (P × P) :=
  normalizedFiniteSnakeLaw.map unitSnakePair

variable {k : ℕ} (s t : Fin k → I) (d c : Fin k → ℝ)

theorem mixedTest_target :
    (∫ x, linearTest s d x.1 * linearTest t c x.2 ∂(unitSnakePairLaw : Measure (P × P))) =
      ∫ x, mixedTest s t d c x ∂(normalizedExcursionRadialBridgeLaw.map
        originalNormalizedRadialUnitPath : Measure P) := by
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let κ := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  let f (x : P × P) := linearTest s d x.1 * linearTest t c x.2
  have hf : Continuous f := ((continuous_linearTest _ _).comp continuous_fst).mul
    ((continuous_linearTest _ _).comp continuous_snd)
  have hInt : Integrable (fun p => f (unitSnakePair p)) (ν ⊗ₘ κ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hf.comp continuous_unitSnakePair).aestronglyMeasurable ?_
    exact ae_of_all _ fun _ => by simp only [f, norm_mul, linearTest_norm, mul_one, le_refl]
  change (∫ x, f x ∂(unitSnakePairLaw : Measure (P × P))) = _
  rw [unitSnakePairLaw, ProbabilityMeasure.toMeasure_map,
    integral_map continuous_unitSnakePair.measurable.aemeasurable hf.aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_map, integral_map
      measurable_originalNormalizedRadialUnitPath.aemeasurable
        (mixedTest s t d c).continuous.measurable.aestronglyMeasurable]
  refine (Measure.integral_compProd hInt).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw,
    unitHeadLaw_variance_nonneg k t c] with e he hVar
  let E : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
  change (∫ z, linearTest s d (originalNormalizedRadialUnitPath e) *
    Complex.exp (((HeadProjection.read t c z : ℝ) : ℂ) * Complex.I)
      ∂finiteSnakeLabelKernelOnPaths zero_le_one E.val) =
    linearTest s d (originalNormalizedRadialUnitPath e) *
      (Real.exp (-max 0 (halfCovariance t c (originalNormalizedRadialUnitPath e))) : ℂ)
  rw [integral_const_mul, finiteSnakeLabelKernelOnPaths_apply_of_valid,
    HeadProjection.read_char t c E]
  simp only [halfCovariance, segmentMin_original]
  rw [max_eq_right (div_nonneg hVar (by norm_num)), Complex.ofReal_exp, neg_div]

theorem mixedTest_limit :
    Tendsto (fun n => ∫ x, linearTest s d x.1 * linearTest t c x.2
      ∂(planePairLaw n : Measure (P × P))) atTop
      (𝓝 (∫ x, linearTest s d x.1 * linearTest t c x.2 ∂(unitSnakePairLaw : Measure (P × P)))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (centeredShapeLaw_limit.comp (tendsto_add_atTop_nat 1)) (mixedTest s t d c)
  rw [mixedTest_target]
  apply h.congr_dist
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ (totalBound_tendsto c)
  filter_upwards [(markBound_tendsto c).eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [dist_comm, dist_eq_norm]
  exact mixedTest_error s t d c n hn.le

/-- The law of the original height-label pair converges to the genuine snake
law on the two continuous unit-time paths. -/
theorem original_planePairLaw_limit :
    Tendsto planePairLaw atTop (𝓝 unitSnakePairLaw) :=
  tendsto_path_pair _ _ planePair_tight (fun _ => mixedTest_limit)

end WP.V5.Brownian.MeasuredReroot
