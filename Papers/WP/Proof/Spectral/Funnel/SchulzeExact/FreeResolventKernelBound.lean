import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualHolomorphicDominatedIntegral

/-! The explicit free hyperbolic Green kernel and the right-half-plane
power bound used in the measured elementary-cylinder diagonal tail. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Function MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private def betaProfile (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (z - 1)

private def freeKernelIntegrand (p : ℂ × ℝ) (x : ℝ) : ℂ :=
  betaProfile p.1 x * ((4 * x + p.2 : ℝ) : ℂ) ^ (-p.1)

/-- The explicit free kernel at twice the difference between the
hyperbolic cosine of distance and one. -/
def freeHyperbolicResolventKernel (z : ℂ) (t : ℝ) : ℂ :=
  ((4 : ℂ) ^ (z - 1) / (Real.pi : ℂ)) *
    ∫ x in Ioo (0 : ℝ) 1, freeKernelIntegrand (z,t) x

private theorem betaEnvelope_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => ‖betaProfile r x‖) (Ioo 0 1) := by
  have h : 0 < ((r : ℝ) : ℂ).re := hr
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)).mp (Complex.betaIntegral_convergent h h)
  exact (hm.mono_set Ioo_subset_Ioc_self).norm

private theorem freeKernelIntegrand_continuousAt_parameter (p : ℂ × ℝ) (x : ℝ)
    (hx : x ∈ Ioo 0 1) (ht : 0 < p.2) :
    ContinuousAt (fun q => freeKernelIntegrand q x) p := by
  have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
  have hY : 1 - (x : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
  have hT : ((4 * x + p.2 : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by linarith [hx.1])
  have hZ : ContinuousAt (fun q : ℂ × ℝ => q.1 - 1) p := by fun_prop
  have hN : ContinuousAt (fun q : ℂ × ℝ => -q.1) p := by fun_prop
  have hR : ContinuousAt (fun q : ℂ × ℝ => ((4 * x + q.2 : ℝ) : ℂ)) p :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).continuousAt
  exact ((continuousAt_const.cpow hZ hX).mul
    (continuousAt_const.cpow hZ hY)).mul (hR.cpow hN hT)

private theorem freeKernelIntegrand_continuousOn_radial (p : ℂ × ℝ) (ht : 0 < p.2) :
    ContinuousOn (freeKernelIntegrand p) (Ioo 0 1) := by
  intro x hx
  have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
  have hY : 1 - (x : ℂ) ∈ slitPlane := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
  have hT : ((4 * x + p.2 : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by linarith [hx.1])
  have hC : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
  have hR : ContinuousAt (fun y : ℝ => ((4 * y + p.2 : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)).continuousAt
  exact (((hC.cpow continuousAt_const hX).mul
    ((continuousAt_const.sub hC).cpow continuousAt_const hY)).mul
    (hR.cpow continuousAt_const hT)).continuousWithinAt

private theorem freeKernelIntegrand_majorant (p : ℂ × ℝ) (r : ℝ) (hr : 0 < r)
    (hR : r ≤ p.1.re) (ht : 0 < p.2) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    ‖freeKernelIntegrand p x‖ ≤ ‖betaProfile r x‖ * p.2 ^ (-p.1.re) := by
  have hX := hx.1
  have hY := sub_pos.mpr hx.2
  have hT : 0 < 4 * x + p.2 := by linarith
  have hTerm : p.2 ^ (-p.1.re) ≥ (4 * x + p.2) ^ (-p.1.re) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  have hC : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one]
  have hN (z : ℂ) : ‖betaProfile z x‖ = x ^ (z.re - 1) * (1 - x) ^ (z.re - 1) := by
    simp only [betaProfile, hC, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
      Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.one_re]
  rw [freeKernelIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hT, Complex.neg_re]
  apply mul_le_mul _ hTerm (Real.rpow_nonneg hT.le _) (norm_nonneg _)
  rw [hN, hN, Complex.ofReal_re]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hX hx.2.le (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hY (by linarith) (by linarith))
    (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hX.le _)

private theorem decaying_power_upper (r R T t z : ℝ) (hT : 0 < T) (ht : T ≤ t)
    (hR : r ≤ z) (hz : z ≤ R) :
    t ^ (-z) ≤ (min T 1) ^ (r - R) * t ^ (-r) := by
  have hm : 0 < min T 1 := lt_min hT zero_lt_one
  have ht₀ : 0 < t := hT.trans_le ht
  calc
    _ = t ^ (r - z) * t ^ (-r) := by
      rw [← Real.rpow_add ht₀]
      congr 1
      ring
    _ ≤ (min T 1) ^ (r - z) * t ^ (-r) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hm ((min_le_left T 1).trans ht) (sub_nonpos.mpr hR))
      (Real.rpow_nonneg ht₀.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hm (min_le_right T 1) (by linarith))
      (Real.rpow_nonneg ht₀.le _)

/-- Uniform decay on each closed right-half-plane strip once the
distance variable is bounded away from the singular point. -/
theorem free_hyperbolic_resolvent_kernel_power_bound (r R T : ℝ) (hr : 0 < r)
    (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (t : ℝ), r ≤ z.re → z.re ≤ R → T ≤ t →
      ‖freeHyperbolicResolventKernel z t‖ ≤ C * t ^ (-r) := by
  let B := ∫ x in Ioo (0 : ℝ) 1, ‖betaProfile r x‖
  let C := (4 : ℝ) ^ (R - 1) / Real.pi * (B * (min T 1) ^ (r - R))
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) Real.pi_pos.le)
      (mul_nonneg hB (Real.rpow_nonneg (le_min hT.le zero_le_one) _))
  refine ⟨C,hC,?_⟩
  intro z t hz hz' ht
  have ht₀ := hT.trans_le ht
  have hInt : IntegrableOn (fun x : ℝ => ‖betaProfile r x‖ * t ^ (-z.re)) (Ioo 0 1) :=
    (betaEnvelope_integrable r hr).mul_const _
  have hIntBound : ‖∫ x in Ioo (0 : ℝ) 1, freeKernelIntegrand (z,t) x‖ ≤ B * t ^ (-z.re) := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le hInt
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact freeKernelIntegrand_majorant (z,t) r hr hz ht₀ x hx
  have hPref : ‖(4 : ℂ) ^ (z - 1) / (Real.pi : ℂ)‖ ≤ (4 : ℝ) ^ (R - 1) / Real.pi := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (4 : ℝ)), Complex.sub_re,
      Complex.one_re]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right hz' 1)) Real.pi_pos.le
  rw [freeHyperbolicResolventKernel,norm_mul]
  calc
    _ ≤ (4 : ℝ) ^ (R - 1) / Real.pi * (B * t ^ (-z.re)) :=
      mul_le_mul hPref hIntBound (norm_nonneg _) (by positivity)
    _ ≤ (4 : ℝ) ^ (R - 1) / Real.pi * (B * ((min T 1) ^ (r - R) * t ^ (-r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (decaying_power_upper r R T t z.re hT ht hz hz') hB) (by positivity)
    _ = C * t ^ (-r) := by dsimp only [C]; ring

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

/-- The explicit free kernel is jointly continuous away from the
diagonal and for positive real part of its spectral parameter. -/
theorem free_hyperbolic_resolvent_kernel_continuousOn :
    ContinuousOn (fun p : ℂ × ℝ => freeHyperbolicResolventKernel p.1 p.2)
      {p | 0 < p.1.re ∧ 0 < p.2} := by
  intro p hp
  let r := p.1.re / 2
  let R := p.1.re + 1
  let T := p.2 / 2
  let B : Set (ℂ × ℝ) := {q | r ≤ q.1.re ∧ q.1.re ≤ R ∧ T ≤ q.2}
  let M := (min T 1) ^ (r - R) * T ^ (-r)
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hr : 0 < r := half_pos hp.1
  have ht : 0 < T := half_pos hp.2
  have hClosed : B ∈ 𝓝 p := by
    let U : Set (ℂ × ℝ) := {q | r < q.1.re ∧ q.1.re < R ∧ T < q.2}
    have hRe : Continuous (fun q : ℂ × ℝ => q.1.re) :=
      Complex.continuous_re.comp continuous_fst
    have hU : IsOpen U :=
      (isOpen_lt continuous_const hRe).inter ((isOpen_lt hRe continuous_const).inter
        (isOpen_lt continuous_const continuous_snd))
    have hpU : p ∈ U := ⟨by dsimp only [r]; linarith [hp.1],
      by dsimp only [R]; linarith,by dsimp only [T]; linarith [hp.2]⟩
    exact Filter.mem_of_superset (hU.mem_nhds hpU) fun q h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  have hInt : ContinuousOn (fun q => ∫ x, freeKernelIntegrand q x ∂μ) B := by
    apply continuousOn_of_dominated (bound := fun x => ‖betaProfile r x‖ * M)
    · intro q hq
      exact (freeKernelIntegrand_continuousOn_radial q (ht.trans_le hq.2.2)).aestronglyMeasurable
        measurableSet_Ioo
    · intro q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hT₀ := ht.trans_le hq.2.2
      have hBound : q.2 ^ (-q.1.re) ≤ M := by
        calc
          _ ≤ (min T 1) ^ (r - R) * q.2 ^ (-r) :=
            decaying_power_upper r R T q.2 q.1.re ht hq.2.2 hq.1 hq.2.1
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ht hq.2.2 (neg_nonpos.mpr hr.le))
            (Real.rpow_nonneg (le_min ht.le zero_le_one) _)
      exact (freeKernelIntegrand_majorant q r hr hq.1 hT₀ x hx).trans
        (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))
    · exact (betaEnvelope_integrable r hr).mul_const M
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact fun q hq => (freeKernelIntegrand_continuousAt_parameter q x hx
        (ht.trans_le hq.2.2)).continuousWithinAt
  have hInt' : ContinuousAt (fun q => ∫ x, freeKernelIntegrand q x ∂μ) p :=
    (hInt p (mem_of_mem_nhds hClosed)).continuousAt hClosed
  have hP : ContinuousAt (fun q : ℂ × ℝ => (4 : ℂ) ^ (q.1 - 1) / (Real.pi : ℂ)) p := by
    have hZ : ContinuousAt (fun q : ℂ × ℝ => q.1 - 1) p := by fun_prop
    exact (hZ.const_cpow (Or.inl (by norm_num))).div_const _
  exact (hP.mul hInt').continuousWithinAt

/-- The same original free Green kernel continues holomorphically off
the diagonal. Local spectral strips have the true beta-integrable
majorant before any deck summation. -/
theorem free_hyperbolic_resolvent_kernel_analyticOnNhd (t : ℝ) (ht : 0 < t) :
    AnalyticOnNhd ℂ (fun z => freeHyperbolicResolventKernel z t) {z | 0 < z.re} := by
  intro z hz
  let r := z.re / 2
  let R := z.re + 1
  let V : Set ℂ := {w | r < w.re ∧ w.re < R}
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let F (w : ℂ) (x : ℝ) := freeKernelIntegrand (w,t) x
  let M := (min t 1) ^ (r - R) * t ^ (-r)
  have hz₀ : 0 < z.re := hz
  have hr : 0 < r := half_pos hz₀
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hzV : z ∈ V := ⟨by dsimp only [r]; linarith only [hz₀],by dsimp only [R]; linarith⟩
  have hF (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (freeKernelIntegrand_continuousOn_radial (w,t) ht).aestronglyMeasurable measurableSet_Ioo
  have hHol : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => F w x) V := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    intro w _
    have hX : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx.1
    have hY : 1 - (x : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub]
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx.2)
    have hT : ((4 * x + t : ℝ) : ℂ) ∈ slitPlane :=
      ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    have hExp : DifferentiableAt ℂ (fun q : ℂ => q - 1) w := by fun_prop
    have hNeg : DifferentiableAt ℂ (fun q : ℂ => -q) w := by fun_prop
    exact (((differentiableAt_const _).cpow hExp hX).mul
      ((differentiableAt_const _).cpow hExp hY) |>.mul
        ((differentiableAt_const _).cpow hNeg hT)).differentiableWithinAt
  have hBound : ∀ᵐ x ∂μ, ∀ w ∈ V, ‖F w x‖ ≤ ‖betaProfile r x‖ * M := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx w hw
    exact (freeKernelIntegrand_majorant (w,t) r hr hw.1.le ht x hx).trans
      (mul_le_mul_of_nonneg_left (decaying_power_upper r R t t w.re ht le_rfl hw.1.le hw.2.le)
        (norm_nonneg _))
  have hInt := WP.Analysis.differentiableOn_integral_of_holomorphic_dominated hV hF hHol hBound
    ((betaEnvelope_integrable r hr).mul_const M)
  have hPref : DifferentiableOn ℂ (fun w : ℂ => (4 : ℂ) ^ (w - 1) / (Real.pi : ℂ)) V := by
    intro w _
    exact (((differentiableAt_id.sub_const (1 : ℂ)).const_cpow (Or.inl (by norm_num))).div_const
      _).differentiableWithinAt
  exact ((hPref.mul hInt).analyticOnNhd hV) z hzV

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

private theorem freeKernelIntegrand_near_diagonal (s t x : ℝ) (hs : 1 < s) (ht : 0 < t)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖freeKernelIntegrand ((s : ℂ),t) x‖ ≤ x ^ (-(3/4 : ℝ)) * t ^ (-(1/4 : ℝ)) := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hY : 0 < 1 - x := sub_pos.mpr hx1
  have hDenom : 0 < 4 * x + t := by linarith
  have hSoftDenom : 0 < x + t := add_pos hx0 ht
  have hYpow : (1 - x) ^ (s - 1) ≤ 1 :=
    Real.rpow_le_one hY.le (by linarith) (by linarith)
  have hexponent : 0 ≤ s - 1 := by linarith
  rw [freeKernelIntegrand,betaProfile,norm_mul,norm_mul]
  simp only [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.norm_cpow_eq_rpow_re_of_pos hY,
    Complex.norm_cpow_eq_rpow_re_of_pos hDenom,Complex.sub_re,Complex.neg_re,
    Complex.ofReal_re,Complex.one_re]
  calc
    _ ≤ x ^ (s - 1) * (x + t) ^ (-s) := by
      apply mul_le_mul _ _ (Real.rpow_nonneg hDenom.le _) (Real.rpow_nonneg hx0.le _)
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hYpow (Real.rpow_nonneg hx0.le (s - 1))
      · exact Real.rpow_le_rpow_of_nonpos hSoftDenom (by linarith) (by linarith)
    _ ≤ (x + t) ^ (s - 1) * (x + t) ^ (-s) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx0.le (by linarith) hexponent)
        (Real.rpow_nonneg hSoftDenom.le _)
    _ = (x + t) ^ (-(3/4 : ℝ)) * (x + t) ^ (-(1/4 : ℝ)) := by
      rw [← Real.rpow_add hSoftDenom, ← Real.rpow_add hSoftDenom]
      congr 1
      ring
    _ ≤ _ :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num))
        (Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num))
        (Real.rpow_nonneg hSoftDenom.le _) (Real.rpow_nonneg hx0.le _)

/-- A locally integrable subroot bound for the physical radial Green
kernel, with the same kernel normalization as the diagonal flux. -/
theorem free_hyperbolic_resolvent_kernel_near_diagonal_bound (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      ‖freeHyperbolicResolventKernel (s : ℂ) t‖ ≤ C * t ^ (-(1/4 : ℝ)) := by
  let B := ∫ x in Ioo (0 : ℝ) 1, x ^ (-(3/4 : ℝ))
  let P := ‖(4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)‖
  have hB : 0 ≤ B := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Real.rpow_nonneg hx.1.le _
  refine ⟨P * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  intro t ht
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(3/4 : ℝ))) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set Ioo_subset_Ioc_self
  have hIntBound : ‖∫ x in Ioo (0 : ℝ) 1, freeKernelIntegrand ((s : ℂ),t) x‖ ≤
      B * t ^ (-(1/4 : ℝ)) := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hint.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact freeKernelIntegrand_near_diagonal s t x hs ht hx
  rw [freeHyperbolicResolventKernel,norm_mul]
  calc
    _ ≤ P * (B * t ^ (-(1/4 : ℝ))) := mul_le_mul_of_nonneg_left hIntBound (norm_nonneg _)
    _ = _ := by ring

end WP.V5.Spectral.SchulzeExact
