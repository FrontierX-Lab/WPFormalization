import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.HarmonicOuterFirstRate
import Math.Analysis.GaussianFourier
/-! Ordinary scalar Fourier cutoff and Gaussian operations. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP.Analysis MeasureTheory Set
open scoped Topology

def scaledRealFourier (f:ℝ→ℂ) (h:ℕ) (t:ℝ) : ℝ :=
  if |t| ≤ Real.pi*Real.sqrt (h:ℝ) then (f (t/Real.sqrt (h:ℝ))^h).re else 0

def varianceGaussian (v t:ℝ) : ℝ := Real.exp (-v/2*t^2)

lemma scaledRealFourier_indicator (f:ℝ→ℂ) (h:ℕ) : scaledRealFourier f h=
    (Icc (-(Real.pi*Real.sqrt (h:ℝ))) (Real.pi*Real.sqrt (h:ℝ))).indicator
      (fun t:ℝ => (f (t/Real.sqrt (h:ℝ))^h).re) := by
  ext t
  simp only [scaledRealFourier,Set.indicator_apply,Set.mem_Icc,←abs_le]

lemma scaledRealFourier_integrable (f:ℝ→ℂ) (hf:Continuous f) (h:ℕ) :
    Integrable (scaledRealFourier f h) volume := by
  have hc : Continuous (fun t:ℝ => (f (t/Real.sqrt (h:ℝ))^h).re) :=
    Complex.continuous_re.comp ((hf.comp (continuous_id.div_const _)).pow h)
  rw [scaledRealFourier_indicator]
  exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma varianceGaussian_integrable (v:ℝ) (hv:0 < v) : Integrable (varianceGaussian v) volume := by
  have h := integrable_exp_neg_mul_sq (half_pos hv)
  convert h using 1
  ext t
  unfold varianceGaussian
  congr 1
  ring

lemma varianceGaussian_normalized_integral (v:ℝ) (hv:0 < v) :
    (2*Real.pi)⁻¹*(∫t:ℝ,varianceGaussian v t)=1/Real.sqrt (2*Real.pi*v) := by
  have he : varianceGaussian v=(fun t:ℝ => Real.exp (-(v/2)*t^2)) := by ext t;unfold varianceGaussian;congr 1;ring
  rw [he,integral_gaussian]
  have hp : 0 < 2*Real.pi := by positivity
  have hs : 0 < Real.sqrt (2*Real.pi*v) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (Real.pi/(v/2))*Real.sqrt (2*Real.pi*v)=2*Real.pi := by
    rw [←Real.sqrt_mul (by positivity : 0 ≤ Real.pi/(v/2))]
    have hmul : Real.pi/(v/2)*(2*Real.pi*v)=(2*Real.pi)^2 := by field_simp
    rw [hmul,Real.sqrt_sq hp.le]
  apply (eq_div_iff hs.ne').mpr
  calc
    _ = (2*Real.pi)⁻¹*(Real.sqrt (Real.pi/(v/2))*Real.sqrt (2*Real.pi*v)) := by ring
    _ = 1 := by rw [hprod,inv_mul_cancel₀ hp.ne']

end WP.V5.FoundationsTiltedSaddleProof
