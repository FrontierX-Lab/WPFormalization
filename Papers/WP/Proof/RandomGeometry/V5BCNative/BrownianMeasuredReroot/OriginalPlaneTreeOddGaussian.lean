import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerCandidate

/-! Characteristic functions of all finite linear observations of the arity bridge. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped unitInterval NNReal RealInnerProductSpace

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev WPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev aVar := actualBCMarkedProjectionVariance (1, 0)
private def coord (t : I) (B : WPath) : ℝ := actualMarkedBridgeWiener 0 B t

private theorem coord_lp (t : I) : MemLp (coord t) 2 W := by
  unfold coord
  simpa only [actualMarkedBridgeWiener, ContinuousMap.coe_mk, mul_zero, add_zero] using
    (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw_eval t).memLp_two

variable {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

private def observation (B : WPath) : ℝ := ∑ i, c i * coord (t i) B

private theorem observation_gaussian : HasGaussianLaw (observation t c) W := by
  classical
  let S := Finset.univ.image t
  let proj (i : Fin k) : (S → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  let L := ∑ i, c i • proj i
  convert (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw S).map L using 1
  funext B
  simp [observation, coord, actualMarkedBridgeWiener, L, proj]

private theorem observation_mean : (∫ B, observation t c B ∂W) = 0 := by
  unfold observation
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul]
    simp only [coord, actualMarkedBridgeWiener_mean, mul_zero]
  intro i _
  exact ((coord_lp (t i)).integrable (by norm_num)).const_mul _

private theorem observation_variance :
    Var[observation t c; W] =
      aVar * ∑ i, ∑ j, c i * c j * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ)) := by
  rw [← covariance_self (observation_gaussian t c).aemeasurable]
  have h (i : Fin k) : MemLp (fun B => c i * coord (t i) B) 2 W :=
    (coord_lp (t i)).const_mul _
  unfold observation
  rw [covariance_fun_sum_fun_sum h h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  change c i * (c j * cov[fun B => actualMarkedBridgeWiener 0 B (t i),
    fun B => actualMarkedBridgeWiener 0 B (t j); W]) = _
  rw [actualMarkedBridgeWiener_covariance]
  ring

theorem wiener_linear_char :
    (∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
      ∂(actualMarkedBridgeWienerLaw 0 : Measure C(I, ℝ))) =
    Complex.exp (((-(actualBCMarkedProjectionVariance (1, 0) *
      (∑ i, ∑ j, c i * c j * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ)))) /
        2 : ℝ) : ℂ)) := by
  have hg := observation_gaussian t c
  have hc := hg.charFun_map_eq (1 : ℝ)
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)] at hc
  simp only [Real.inner_apply, mul_one, one_mul,
    observation_mean, observation_variance] at hc
  have htest : Continuous (fun x : C(I, ℝ) =>
      Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)) := by fun_prop
  rw [actualMarkedBridgeWienerLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_actualMarkedBridgeWiener 0).aemeasurable htest.aestronglyMeasurable]
  refine hc.trans ?_
  congr 1
  push_cast
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
