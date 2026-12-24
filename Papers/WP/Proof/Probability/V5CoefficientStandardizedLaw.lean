import Papers.WP.Proof.HigherOrder.V5ProfileAndCoefficientLaw
import Papers.WP.Proof.RandomGeometry.BoltzmannCuspLaw
import Papers.WP.Proof.Volumes.MarkedGaussianChartCore
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Genuine standardized pushforwards of the original marked coefficient
masses. The fallback at unstable indices is an auxiliary proof device only. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.V5.Stage1.EasyNumerical Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

private def weightedLaw (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (q : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map
    (⟨(BoltzmannCusp.pmfOfWeights w hw hs).toMeasure,inferInstance⟩ : ProbabilityMeasure ℕ) q

private lemma weightedLaw_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (q : ℕ → ℝ) (f : ℝ → E) (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(weightedLaw w hw hs q : Measure ℝ) = ∑' k, w k • f (q k) := by
  change (∫ y, f y ∂((BoltzmannCusp.pmfOfWeights w hw hs).toMeasure.map q)) = _
  rw [integral_map (measurable_of_countable q).aemeasurable hf.aestronglyMeasurable,
    BoltzmannCusp.pmfOfWeights_toMeasure,
    integral_sum_dirac (fun k => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hw _)]

/-- The original coefficient masses pushed forward by the source centering and scale. -/
def actualLaw (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) : ProbabilityMeasure ℝ :=
  weightedLaw (cuspMass P g p · x) (coefficient_law_proved P g p hp hs x hx).1
    (coefficient_law_proved P g p hp hs x hx).2
    (fun k => ((k:ℝ)-(complexity g p:ℝ)*Psi x)/Real.sqrt ((complexity g p:ℝ)*euler Psi x))

lemma actualLaw_cdf (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) (t : ℝ) :
    ((actualLaw P g p hp hs x hx : Measure ℝ) (Iic t)).toReal =
      ∑' k : ℕ, if ((k:ℝ)-(complexity g p:ℝ)*Psi x)/
        Real.sqrt ((complexity g p:ℝ)*euler Psi x) ≤ t then cuspMass P g p k x else 0 := by
  change (actualLaw P g p hp hs x hx : Measure ℝ).real (Iic t) = _
  rw [←integral_indicator_one measurableSet_Iic]
  change (∫ y, (Iic t).indicator (fun _ : ℝ => (1:ℝ)) y ∂
    (weightedLaw _ _ _ _ : Measure ℝ)) = _
  rw [weightedLaw_integral _ _ _ _ _ (stronglyMeasurable_const.indicator measurableSet_Iic)]
  apply tsum_congr
  intro k
  by_cases hk : ((k:ℝ)-(complexity g p:ℝ)*Psi x)/Real.sqrt ((complexity g p:ℝ)*euler Psi x) ≤ t
  · have hmem : ((k:ℝ)-(complexity g p:ℝ)*Psi x)/
        Real.sqrt ((complexity g p:ℝ)*euler Psi x) ∈ Iic t := hk
    rw [Set.indicator_of_mem hmem,ite_eq_left hk]
    exact mul_one _
  · have hmem : ((k:ℝ)-(complexity g p:ℝ)*Psi x)/
        Real.sqrt ((complexity g p:ℝ)*euler Psi x) ∉ Iic t := hk
    rw [Set.indicator_of_notMem hmem,ite_eq_right hk]
    exact mul_zero _

private lemma pgf_circle_hasSum (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) (θ : ℝ) :
    HasSum (fun k : ℕ => (cuspMass P g p k x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)^k)
      (markedPGF P g p x (Complex.exp ((θ:ℂ)*Complex.I))) := by
  have hR : 0 < xCritical/x := div_pos Analysis.critical_x_pos hx.1
  have hr : ‖Complex.exp ((θ:ℂ)*Complex.I)‖ < xCritical/x := by
    rw [Complex.norm_exp_ofReal_mul_I]
    exact (one_lt_div hx.1).mpr hx.2
  have he := PositiveConvolution.analytic_ball_hasSum (markedPGF P g p x) (xCritical/x) hR
    (fun z hz => markedPGF_analytic_disk P g p x hx z
      (by simpa only [Metric.mem_ball,dist_zero_right] using hz)) _ hr
  simpa only [markedPGF_coeff P g p hp hs x hx] using he

lemma actualLaw_charFun (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) (t : ℝ) :
    charFun (actualLaw P g p hp hs x hx : Measure ℝ) t =
      realCenteredMarkedGenerating P g p x ((complexity g p:ℝ)*Psi x)
        (Real.sqrt ((complexity g p:ℝ)*euler Psi x)) ((t:ℂ)*Complex.I) := by
  let μ : ℝ := (complexity g p:ℝ)*Psi x
  let σ : ℝ := Real.sqrt ((complexity g p:ℝ)*euler Psi x)
  rw [charFun_apply_real]
  simp_rw [←Complex.ofReal_mul]
  change (∫ y, Complex.exp (((t*y:ℝ):ℂ)*Complex.I) ∂(weightedLaw _ _ _ _ : Measure ℝ)) = _
  rw [weightedLaw_integral _ _ _ _ _ (by fun_prop)]
  have he := (pgf_circle_hasSum P g p hp hs x hx (t/σ)).mul_left
    (Complex.exp (-((μ*t/σ:ℝ):ℂ)*Complex.I))
  have heq : (fun k : ℕ => cuspMass P g p k x •
      Complex.exp (((t*(((k:ℝ)-μ)/σ):ℝ):ℂ)*Complex.I)) =
      (fun k : ℕ => Complex.exp (-((μ*t/σ:ℝ):ℂ)*Complex.I)*
        ((cuspMass P g p k x:ℂ)*Complex.exp (((t/σ:ℝ):ℂ)*Complex.I)^k)) := by
    funext k
    rw [Complex.real_smul,←Complex.exp_nat_mul]
    have harg : (((t*(((k:ℝ)-μ)/σ):ℝ):ℂ)*Complex.I) =
        -((μ*t/σ:ℝ):ℂ)*Complex.I+(k:ℂ)*(((t/σ:ℝ):ℂ)*Complex.I) := by
      push_cast
      ring
    rw [harg,Complex.exp_add]
    ring
  rw [heq,he.tsum_eq]
  have ha : -((μ*t/σ:ℝ):ℂ)*Complex.I = -(μ:ℂ)*((t:ℂ)*Complex.I)/(σ:ℂ) := by
    push_cast
    ring
  have hb : ((t/σ:ℝ):ℂ)*Complex.I = ((t:ℂ)*Complex.I)/(σ:ℂ) := by
    push_cast
    ring
  change Complex.exp (-((μ*t/σ:ℝ):ℂ)*Complex.I)*
      markedPGF P g p x (Complex.exp (((t/σ:ℝ):ℂ)*Complex.I)) =
    Complex.exp (-(μ:ℂ)*((t:ℂ)*Complex.I)/(σ:ℂ))*
      markedPGF P g p x (Complex.exp (((t:ℂ)*Complex.I)/(σ:ℂ)))
  rw [ha,hb]

private def fallbackLaw : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,inferInstance⟩

/-- A fallback exists only to make an everywhere-defined sequence of probabilities;
all final coefficient formulas are recovered on the eventual stable tail. -/
def auxiliaryLaw (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) : ProbabilityMeasure ℝ :=
  if hs : Stable g p then actualLaw P g p hp hs x hx else fallbackLaw

end WP.V5.Stage1.CoefficientCLT
