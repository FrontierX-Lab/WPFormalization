import Papers.WP.Proof.Spectral.MultiplierExistence
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.MultiplierProperties
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
open scoped Topology FourierTransform Convolution ComplexConjugate

lemma continuous_h (b : HuangMultiplier) : Continuous b.h := (multiplier_h_smooth b).continuous
lemma integrable_h (b : HuangMultiplier) : Integrable b.h :=
  (continuous_h b).integrable_of_hasCompactSupport (multiplier_h_compact b)

lemma integrable_h_mul (b : HuangMultiplier) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun u => b.h u*g u) :=
  ((continuous_h b).mul hg).integrable_of_hasCompactSupport
    ((multiplier_h_compact b).mul_right (f' := g))

lemma integrable_h_exp (b : HuangMultiplier) (τ : ℝ) :
    Integrable (fun u => b.h u*Real.exp (τ*u)) :=
  integrable_h_mul b _ (by fun_prop)

lemma integrable_h_cosh (b : HuangMultiplier) (τ : ℝ) :
    Integrable (fun u => b.h u*Real.cosh (τ*u)) :=
  integrable_h_mul b _ (by fun_prop)

lemma even_exp_integral (b : HuangMultiplier) (τ : ℝ) :
    (∫ u, b.h u*Real.exp (τ*u)) = b.imaginaryValue τ := by
  have hn : (∫ u, b.h u*Real.exp (-(τ*u))) = ∫ u, b.h u*Real.exp (τ*u) := by
    have h := integral_neg_eq_self (fun u => b.h u*Real.exp (τ*u)) volume
    have hev : ∀ u, b.h (-u) = b.h u := multiplier_h_even b
    simpa only [hev,mul_neg] using h
  have hcosh : b.imaginaryValue τ =
      ((∫ u, b.h u*Real.exp (τ*u))+(∫ u, b.h u*Real.exp (-(τ*u))))/2 := by
    rw [←integral_add (integrable_h_exp b τ) (by simpa only [neg_mul] using integrable_h_exp b (-τ)),
      ←integral_div]
    apply integral_congr_ae
    filter_upwards [] with u
    rw [Real.cosh_eq]
    ring
  rw [hn] at hcosh
  linarith

lemma imaginary_axis (b : HuangMultiplier) (τ : ℝ) :
    b.f (Complex.I*(τ:ℂ)) = (b.imaginaryValue τ:ℂ) := by
  unfold HuangMultiplier.f
  calc
    (∫ u : ℝ, (b.h u:ℂ)*Complex.exp (-Complex.I*(Complex.I*(τ:ℂ))*(u:ℂ))) =
        ∫ u : ℝ, ((b.h u*Real.exp (τ*u):ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [Complex.ofReal_mul,Complex.ofReal_exp]
      congr 2
      push_cast
      calc
        -Complex.I*(Complex.I*(τ:ℂ))*(u:ℂ) = -(Complex.I^2)*(τ:ℂ)*(u:ℂ) := by ring
        _ = (τ:ℂ)*(u:ℂ) := by rw [Complex.I_sq];ring
    _ = Complex.ofReal (∫ u : ℝ, b.h u*Real.exp (τ*u)) := integral_complex_ofReal
    _ = (b.imaginaryValue τ:ℂ) := by rw [even_exp_integral b τ]

lemma cosh_parameter_lt {a c u : ℝ} (ha : 0 ≤ a) (hac : a < c) (hu : u ≠ 0) :
    Real.cosh (a*u) < Real.cosh (c*u) := by
  apply Real.cosh_lt_cosh.mpr
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (ha.trans hac.le)]
  exact mul_lt_mul_of_pos_right hac (abs_pos.mpr hu)

lemma cosh_parameter_le {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (u : ℝ) :
    Real.cosh (a*u) ≤ Real.cosh (c*u) := by
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (ha.trans hac)]
  exact mul_le_mul_of_nonneg_right hac (abs_nonneg u)

lemma imaginaryValue_lt (b : HuangMultiplier) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    b.imaginaryValue a < b.imaginaryValue c := by
  have hiA := integrable_h_cosh b a
  have hiC := integrable_h_cosh b c
  have hle : ∀ u, b.h u*Real.cosh (a*u) ≤ b.h u*Real.cosh (c*u) :=
    fun u => mul_le_mul_of_nonneg_left (cosh_parameter_le ha hac.le u) (multiplier_h_nonneg b u)
  have hmono := integral_mono hiA hiC hle
  apply lt_of_le_of_ne hmono
  intro heq
  have he := (integral_eq_iff_of_ae_le hiA hiC (Eventually.of_forall hle)).mp heq
  have hn : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have he : {u : ℝ | u = 0} = {(0:ℝ)} := by ext u;simp
    rw [he]
    exact measure_singleton (0:ℝ)
  have hz : b.h =ᵐ[volume] 0 := by
    filter_upwards [he,hn] with u heu hnu
    have hc := cosh_parameter_lt ha hac hnu
    have hp := multiplier_h_nonneg b u
    change b.h u*Real.cosh (a*u) = b.h u*Real.cosh (c*u) at heu
    change b.h u = 0
    nlinarith
  have hm := integral_congr_ae hz
  have hmass : (∫ u, b.h u) = 1 := b.integral_h
  simp only [Pi.zero_apply,integral_zero] at hm
  rw [hmass] at hm
  norm_num at hm

lemma imaginaryValue_zero (b : HuangMultiplier) : b.imaginaryValue 0 = 1 := by
  simpa [HuangMultiplier.imaginaryValue,HuangMultiplier.h] using b.integral_h

lemma imaginaryValue_strictMono (b : HuangMultiplier) : StrictMonoOn b.imaginaryValue (Ioi 0) := by
  intro a ha c hc hac
  exact imaginaryValue_lt b ha.le hac

lemma endpoint_gt_one (b : HuangMultiplier) : 1 < b.endpoint := by
  have h := imaginaryValue_lt b (a := 0) (c := 1/2) le_rfl (by norm_num)
  simpa only [imaginaryValue_zero,HuangMultiplier.endpoint] using h

#print axioms imaginary_axis
#print axioms imaginaryValue_lt
#print axioms imaginaryValue_strictMono
#print axioms endpoint_gt_one
#print axioms continuous_h
#print axioms integrable_h
#print axioms integrable_h_mul
#print axioms integrable_h_exp
#print axioms integrable_h_cosh
#print axioms even_exp_integral
#print axioms cosh_parameter_lt
#print axioms cosh_parameter_le
#print axioms imaginaryValue_zero
end WP.V5.Spectral.MultiplierProperties
