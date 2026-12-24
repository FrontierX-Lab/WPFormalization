import Papers.WP.Proof.Probability.V5CoefficientCharacteristicConvergence

/-! Levy and the Gaussian null boundary convert the actual coefficient
characteristic limit into the literal source CDF convergence. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

private def standardGaussian : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

private lemma standardGaussian_charFun (t : ℝ) :
    charFun (standardGaussian : Measure ℝ) t = Complex.exp (-(t:ℂ)^2/2) := by
  rw [show (standardGaussian : Measure ℝ) = gaussianReal 0 1 from rfl,charFun_gaussianReal]
  simp
  congr 1
  ring

private lemma standardGaussian_cdf (t : ℝ) :
    ((standardGaussian : Measure ℝ) (Iic t)).toReal =
      ∫ z in Iic t, Real.exp (-z^2/2)/Real.sqrt (2*Real.pi) := by
  change (gaussianReal 0 1).real (Iic t) = _
  rw [←integral_indicator_one measurableSet_Iic,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    ←integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    have hpdf : gaussianPDFReal 0 1 z = Real.exp (-z^2/2)/Real.sqrt (2*Real.pi) := by
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      ring
    by_cases hz : z ∈ Iic t
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,hpdf]
      exact mul_one _
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz]
      exact mul_zero _

theorem actual_coefficient_cdf_tendsto (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (gs : ℕ → ℕ) (xs : ℕ → ℝ) (hx : ∀ n, xs n ∈ Ioo (0:ℝ) xCritical)
    (hh : Tendsto (fun n => (complexity (gs n) p:ℝ)) atTop atTop)
    (hμ : Tendsto (fun n => (complexity (gs n) p:ℝ)*Psi (xs n)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => ∑' k : ℕ,
      if ((k:ℝ)-(complexity (gs n) p:ℝ)*Psi (xs n))/
        Real.sqrt ((complexity (gs n) p:ℝ)*euler Psi (xs n)) ≤ t
      then cuspMass P (gs n) p k (xs n) else 0) atTop
      (𝓝 (∫ z in Iic t, Real.exp (-z^2/2)/Real.sqrt (2*Real.pi))) := by
  let μn : ℕ → ProbabilityMeasure ℝ := fun n => auxiliaryLaw P (gs n) p hp (xs n) (hx n)
  have hweak : Tendsto μn atTop (𝓝 standardGaussian) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    rw [standardGaussian_charFun]
    exact actual_characteristic_tendsto P p hp gs xs hx hh hμ u
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hfront : (standardGaussian : Measure ℝ) (frontier (Iic t)) = 0 := by
    change gaussianReal 0 1 (frontier (Iic t)) = 0
    simp only [frontier_Iic,measure_singleton]
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (standardGaussian : Measure ℝ) (Iic t))).comp hm
  rw [standardGaussian_cdf] at hreal
  apply hreal.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have hN : 0 < complexity (gs n) p := by exact_mod_cast hn
  have hs : Stable (gs n) p := by unfold Stable complexity at *; omega
  dsimp only [Function.comp_def,μn,auxiliaryLaw]
  rw [dite_eq_left hs,actualLaw_cdf]

end WP.V5.Stage1.CoefficientCLT
