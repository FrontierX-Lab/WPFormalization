import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The Brownian finite endpoint law in the literal Whitt coordinates. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Finset SpineClassicalProposal WithLp
open scoped Topology RealInnerProductSpace NNReal

def brownianTime (t : Time) : ℝ≥0 := ⟨t.val,t.property.1⟩

theorem brownian_endpoints_charFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)
    {ι : Type*} [Fintype ι] (t : ι → Time) (σ : ℝ) (a : EuclideanSpace ℝ ι) :
    charFun (μ.map (fun ω => toLp 2 (fun j => σ*B (brownianTime (t j)) ω))) a =
      ((Real.exp (-(∑ j,∑ k,a j*a k*(σ^2*min (t j).val (t k).val))/2):ℝ):ℂ) := by
  classical
  let I := univ.image (fun j => brownianTime (t j))
  let X (j : ι) (ω : Ω) := σ*B (brownianTime (t j)) ω
  let Y (ω : Ω) : EuclideanSpace ℝ ι := toLp 2 (fun j => X j ω)
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) := {
    toFun := fun x j => σ*x ⟨brownianTime (t j),mem_image_of_mem _ (mem_univ j)⟩
    map_add' := fun x y => by ext; simp [mul_add]
    map_smul' := fun r x => by ext; simp [mul_left_comm σ]
  }
  have hGauss : HasGaussianLaw Y μ :=
    ((hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw I).map L).map
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  letI : IsGaussian (μ.map Y) := hGauss.isGaussian_map
  have hXlp (j : ι) : MemLp (X j) 2 μ :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval
      (brownianTime (t j))).memLp_two.const_mul _
  have hMean : ∫ y, id y ∂(μ.map Y) = 0 := by
    rw [integral_map hGauss.aemeasurable continuous_id.aestronglyMeasurable]
    apply PiLp.ext
    intro j
    simp only [id_eq,PiLp.zero_apply]
    rw [eval_integral_piLp (fun j => (hXlp j).integrable (by norm_num))]
    change (∫ ω,σ*B (brownianTime (t j)) ω ∂μ) = 0
    rw [integral_const_mul,hB.toIsPreBrownianReal.integral_eval,mul_zero]
  have hCov (j k : ι) : cov[X j, X k; μ] = σ^2*min (t j).val (t k).val := by
    unfold X
    rw [covariance_const_mul_left,covariance_const_mul_right,hB.toIsPreBrownianReal.covariance_eval]
    change σ*(σ*(min ((t j).val) ((t k).val))) = _
    ring
  change charFun (μ.map Y) a = _
  rw [IsGaussian.charFun_eq',hMean,covarianceBilin_apply_pi hXlp]
  simp only [hCov,inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat,neg_div]

end WP.Probability.SpineClassical
