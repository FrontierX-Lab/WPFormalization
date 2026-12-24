import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventScalar
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingTests
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Decay of the actual polynomial weight in the spectral variable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral WP.V5.Spectral.HuangContinuous WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.MultiplierProperties WP.V5.Spectral.ShiftedFourier
open WP.V5.Task2.CriticalMoving
open Set MeasureTheory Polynomial
open scoped FourierTransform SchwartzMap

/-- The original convolution bump has Schwartz decay in exactly the
unscaled Fourier parameter of the closed Laplace multiplier. -/
theorem source_huang_frequency_decay (b : HuangBump) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |r|^k * ‖(traceMovingMultiplier b).f (r:ℂ)‖ ≤ C := by
  let m := traceMovingMultiplier b
  let g : ℝ → ℂ := fun u => ((m.h u : ℝ):ℂ)
  obtain ⟨hc,hs⟩ := actual_convolution_test_smooth_compact b 1 le_rfl
  have hc' : HasCompactSupport g := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hs' : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hs
  let F := hc'.toSchwartzMap hs'
  let c := 2*Real.pi
  have hc0 : 0 < c := by dsimp [c]; positivity
  refine ⟨c^k * (SchwartzMap.seminorm ℝ k 0) (𝓕 F), by positivity, ?_⟩
  intro r
  have hNorm : |r| = c * ‖r/c‖ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hc0]
    field_simp
  have hF : m.f (r:ℂ) = (𝓕 F) (r/c) := by
    change (∫ u : ℝ, g u*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) = _
    rw [unscaled_eq_fourier]
    rfl
  change |r|^k * ‖m.f (r:ℂ)‖ ≤ _
  rw [hNorm,mul_pow,hF,mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 F) k (r/c))
    (pow_nonneg hc0.le k)

/-- The original polynomial spectral multiplier has an integrable cubic
majorant in the nonnegative Laplace energy. -/
theorem source_huang_polynomial_energy_decay (b : HuangBump) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ell ≥ 0,
      (1+ell)^3 * |(Polynomial.X*p).eval (laplaceValue (traceMovingMultiplier b) ell)| ≤ C := by
  let m := traceMovingMultiplier b
  obtain ⟨D,hD,hDecay⟩ := source_huang_frequency_decay b 6
  have ha : 0 < m.endpoint := (zero_lt_one.trans (endpoint_gt_one m))
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := m.endpoint)).image
      p.continuous |>.isBounded.exists_norm_le
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM (p.eval 0) ⟨0,⟨le_rfl,ha.le⟩,rfl⟩)
  refine ⟨M * (27*(D+m.endpoint)),by positivity,?_⟩
  intro ell hell
  let a := laplaceValue m ell
  have haRange : a ∈ Icc 0 m.endpoint := (laplaceValue_range m ell hell).1
  have hP : |p.eval a| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM _ ⟨a,haRange,rfl⟩
  have hPos : 0 ≤ 1+ell := by positivity
  have hBase : (1+ell)^3 * |a| ≤ 27*(D+m.endpoint) := by
    by_cases hSmall : ell ≤ 2
    · rw [abs_of_nonneg haRange.1]
      have hp : (1+ell)^3 ≤ 27 := by
        calc
          _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ hPos (by linarith) _
          _ = _ := by norm_num
      exact (mul_le_mul hp haRange.2 haRange.1 (by norm_num)).trans (by linarith)
    · have hEll : 1/4 ≤ ell := by linarith only [lt_of_not_ge hSmall]
      let r := Real.sqrt (ell-1/4)
      have hr2 : r^2 = ell-1/4 := Real.sq_sqrt (by linarith only [hEll])
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hR : 1+ell ≤ 3*r^2 := by linarith [lt_of_not_ge hSmall]
      have hp : (1+ell)^3 ≤ 27*r^6 := by
        calc
          _ ≤ (3*r^2)^3 := pow_le_pow_left₀ hPos hR _
          _ = _ := by ring
      have haEval : a = (m.f (r:ℂ)).re := by simp only [a,laplaceValue,laplaceParameter_of_ge ell hEll,r]
      calc
        _ ≤ 27*r^6*|a| := mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ ≤ 27*(r^6*‖m.f (r:ℂ)‖) := by
          rw [haEval,mul_assoc]
          gcongr
          exact Complex.abs_re_le_norm _
        _ ≤ 27*(D+m.endpoint) := by
          have h := hDecay r
          rw [abs_of_nonneg hr] at h
          linarith
  change (1+ell)^3 * |(Polynomial.X*p).eval a| ≤ _
  rw [Polynomial.eval_mul,Polynomial.eval_X,abs_mul,← mul_assoc,mul_comm M]
  exact mul_le_mul hBase hP (abs_nonneg _) (by positivity)

end WP.V5.AmbientSpectral
