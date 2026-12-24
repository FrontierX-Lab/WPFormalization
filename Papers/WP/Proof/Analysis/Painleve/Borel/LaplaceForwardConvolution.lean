import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exponential weighting of a real forward convolution. All integrability
and product formulas descend from Mathlib's actual convolution integral. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma expWeighted_forwardConvolution (a : ℂ) (f g : ℝ→ℂ) (t : ℝ) :
    Complex.exp (-a*(t:ℂ))*(∫ s : ℝ in 0..t, f s*g (t-s)) =
      ∫ s : ℝ in 0..t,
        (Complex.exp (-a*(s:ℂ))*f s)*(Complex.exp (-a*((t-s:ℝ):ℂ))*g (t-s)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  calc
    _ = (Complex.exp (-a*(s:ℂ))*Complex.exp (-a*((t-s:ℝ):ℂ)))*(f s*g (t-s)) := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by ring

lemma expWeighted_forwardConvolution_integrable {a : ℂ} {f g : ℝ→ℂ}
    (hf : IntegrableOn (fun t : ℝ => Complex.exp (-a*(t:ℂ))*f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ => Complex.exp (-a*(t:ℂ))*g t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => Complex.exp (-a*(t:ℂ))*
      (∫ s : ℝ in 0..t, f s*g (t-s))) (Ioi 0) := by
  apply ((integrable_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℂ)).integrableOn).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [posConvolution, indicator_of_mem ht, ContinuousLinearMap.mul_apply']
  exact (expWeighted_forwardConvolution a f g t).symm

lemma expWeighted_forwardConvolution_integral {a : ℂ} {f g : ℝ→ℂ}
    (hf : IntegrableOn (fun t : ℝ => Complex.exp (-a*(t:ℂ))*f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ => Complex.exp (-a*(t:ℂ))*g t) (Ioi 0)) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-a*(t:ℂ))*
      (∫ s : ℝ in 0..t, f s*g (t-s))) =
      (∫ t : ℝ in Ioi 0, Complex.exp (-a*(t:ℂ))*f t)*
        (∫ t : ℝ in Ioi 0, Complex.exp (-a*(t:ℂ))*g t) := by
  simp_rw [expWeighted_forwardConvolution]
  exact integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℂ)

end WP.Analysis.PainleveBorel
