import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionDerivative
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Actual quadratic-radial integration, adapted to the exponent 1/2 Euler
operator. This is a literal integral, not a formal inverse operator. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

/-- The substitution t² makes the half-integer Euler resolvent nonsingular. -/
def quadraticRadialAverage (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, f ((t : ℂ) ^ 2 * z)

lemma quadratic_fraction_mem {U : Set ℂ} (hcv : Convex ℝ U) (h0 : 0 ∈ U)
    {z : ℂ} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) ^ 2 * z ∈ U := by
  have ht' : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
  simpa only [Complex.ofReal_pow] using complex_real_fraction_mem hcv h0 hz ht'

lemma quadraticRadialAverage_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (quadraticRadialAverage f)
      (∫ t : ℝ in 0..1, deriv f ((t : ℂ) ^ 2 * z) * (t : ℂ) ^ 2) z := by
  let A : ℂ × ℝ → ℂ := fun p => (p.2 : ℂ) ^ 2 * p.1
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hm : MapsTo A (U ×ˢ Icc (0 : ℝ) 1) U :=
    fun p hp => quadratic_fraction_mem hcv h0 hp.1 hp.2
  have hc : ContinuousOn (fun p : ℂ × ℝ => f (A p)) (U ×ˢ Icc 0 1) :=
    hf.continuousOn.comp hA.continuousOn hm
  have hc' : ContinuousOn (fun p : ℂ × ℝ => deriv f (A p) * (p.2 : ℂ) ^ 2)
      (U ×ˢ Icc 0 1) :=
    (hf.deriv.continuousOn.comp hA.continuousOn hm).mul (by fun_prop)
  exact hasDerivAt_unitInterval_integral_of_continuousOn hU hc hc'
    (fun w hw t ht => by
      simpa only [Function.comp_def, mul_one] using
        ((hf _ (hm (x := (w, t)) ⟨hw, ht⟩)).differentiableAt.hasDerivAt).comp w
          ((hasDerivAt_id w).const_mul ((t : ℂ) ^ 2))) hz

lemma quadraticRadialAverage_analytic {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (quadraticRadialAverage f) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  exact fun z hz => (quadraticRadialAverage_hasDerivAt hU hcv h0 hf hz).differentiableAt.differentiableWithinAt

lemma quadraticRadialAverage_euler_identity {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : 0 ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    quadraticRadialAverage f z + 2 * z * deriv (quadraticRadialAverage f) z = f z := by
  let D : ℝ → ℂ := fun t => f ((t : ℂ) ^ 2 * z) +
    2 * z * (deriv f ((t : ℂ) ^ 2 * z) * (t : ℂ) ^ 2)
  have hc : ContinuousOn (fun t : ℝ => f ((t : ℂ) ^ 2 * z)) (Icc 0 1) :=
    hf.continuousOn.comp (by fun_prop) (fun t ht => quadratic_fraction_mem hcv h0 hz ht)
  have hc' : ContinuousOn (fun t : ℝ => deriv f ((t : ℂ) ^ 2 * z) * (t : ℂ) ^ 2)
      (Icc 0 1) :=
    (hf.deriv.continuousOn.comp (by fun_prop) (fun t ht => quadratic_fraction_mem hcv h0 hz ht)).mul
      (by fun_prop)
  have hD : IntervalIntegrable D volume 0 1 :=
    (hc.intervalIntegrable_of_Icc zero_le_one).add
      ((hc'.intervalIntegrable_of_Icc zero_le_one).const_mul (2 * z))
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r : ℝ => (r : ℂ) * f ((r : ℂ) ^ 2 * z)) (D t) t := by
    have hf' := ((hf _ (quadratic_fraction_mem hcv h0 hz ht)).differentiableAt.hasDerivAt).scomp t
      ((Complex.ofRealCLM.hasDerivAt.pow 2).mul_const z)
    convert Complex.ofRealCLM.hasDerivAt.mul hf' using 1
    · rfl
    · dsimp only [D, Function.comp_def, Pi.mul_apply]
      norm_num only [Pi.pow_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, smul_eq_mul,
        Nat.cast_ofNat, mul_one, one_mul]
      ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht)) hD
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, one_pow, sub_zero] at hFTC
  rw [show (∫ t : ℝ in 0..1, D t) = quadraticRadialAverage f z +
      2 * z * (∫ t : ℝ in 0..1, deriv f ((t : ℂ) ^ 2 * z) * (t : ℂ) ^ 2) by
    dsimp only [D, quadraticRadialAverage]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc zero_le_one)
      ((hc'.intervalIntegrable_of_Icc zero_le_one).const_mul (2 * z)), intervalIntegral.integral_const_mul]] at hFTC
  rw [(quadraticRadialAverage_hasDerivAt hU hcv h0 hf hz).deriv]
  exact hFTC

end WP.Analysis.PainleveBorel
