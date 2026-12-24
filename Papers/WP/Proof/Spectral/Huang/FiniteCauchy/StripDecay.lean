import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.TwistedDerivative

/-! The ORIGINAL F decays uniformly on every finite vertical strip. Only
one explicit compact-bump derivative is needed for finite contour selection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent
open scoped _root_.Topology

lemma twisted_bump_deriv_uniform_bound (b : HuangBump) (T : ℝ) (hT : 0 ≤ T)
    (tau u : ℝ) (htau : |tau| ≤ T) :
    ‖deriv (twistedBump b tau) u‖ ≤
      (|deriv (huangBumpConvolution b) u|+T*|huangBumpConvolution b u|) * Real.exp (T*|u|) := by
  rw [twisted_bump_deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlo : |deriv (huangBumpConvolution b) u+tau*huangBumpConvolution b u| ≤
      |deriv (huangBumpConvolution b) u|+T*|huangBumpConvolution b u| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htau (abs_nonneg _))
  have he : tau*u ≤ T*|u| := (le_abs_self (tau*u)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right htau (abs_nonneg _))
  exact mul_le_mul hlo (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (add_nonneg (abs_nonneg _) (mul_nonneg hT (abs_nonneg _)))

theorem source_multiplier_uniform_frequency_bound (b : HuangBump) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (tau r : ℝ), |tau| ≤ T →
      |r| *‖unscaledTransform (twistedBump b tau) (r : ℂ)‖ ≤ C := by
  have hh : ContDiff ℝ (⊤ : ℕ∞) (huangBumpConvolution b) :=
    real_convolution_smooth b.compact_support b.smooth b.smooth.continuous
  have hc := bump_convolution_compact b
  let H : ℝ → ℝ := fun u =>
    (|deriv (huangBumpConvolution b) u|+T*|huangBumpConvolution b u|) * Real.exp (T*|u|)
  have hHi : Integrable H := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hh.continuous_deriv (by simp)).abs.add (continuous_const.mul hh.continuous.abs)).mul (by fun_prop)
    · exact (hc.deriv.abs.add hc.abs.mul_left).mul_right
  have hH0 : 0 ≤ ∫ u : ℝ, H u := integral_nonneg (fun u =>
    mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hT (abs_nonneg _))) (Real.exp_pos _).le)
  refine ⟨(∫ u : ℝ, H u)+1, by linarith, ?_⟩
  intro tau r htau
  have hd := twisted_bump_frequency_bound b tau r
  obtain ⟨hds,hcs⟩ := twisted_bump_smooth_compact b tau
  have hdi : Integrable (deriv (twistedBump b tau)) :=
    (hds.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcs.deriv
  have hle : (∫ u : ℝ, ‖deriv (twistedBump b tau) u‖) ≤ ∫ u : ℝ, H u :=
    integral_mono hdi.norm hHi (fun u => twisted_bump_deriv_uniform_bound b T hT tau u htau)
  exact hd.trans (hle.trans (by linarith))

lemma actual_source_twisted_transform (b : HuangBump) (sigma r : ℝ) :
    sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) =
      unscaledTransform (twistedBump b (sigma-1/2)) (r : ℂ) := by
  exact source_multiplier_twist b sigma r

/-- The source chooses a SINGLE horizontal height before all real parts in
the finite strip. This is actual F, not a supplied Fourier-decay interface. -/
theorem actual_finite_strip_small (b : HuangBump) (a d eps : ℝ) (heps : 0 < eps) :
    ∃ R : ℝ, 0 < R ∧ ∀ (sigma r : ℝ), sigma ∈ Icc a d → R ≤ |r| →
      ‖sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))‖ < eps := by
  let T : ℝ := |a|+|d|+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨C,hC,hbound⟩ := source_multiplier_uniform_frequency_bound b T hT
  refine ⟨C/eps+1, by positivity, ?_⟩
  intro sigma r hs hr
  have habs : |sigma-1/2| ≤ T := by
    apply abs_le.mpr
    constructor <;> dsimp [T] <;> linarith [hs.1, hs.2, le_abs_self a, neg_abs_le a, le_abs_self d, neg_abs_le d]
  have hh := hbound (sigma-1/2) r habs
  rw [← actual_source_twisted_transform] at hh
  have hpos : 0 < |r| := lt_of_lt_of_le (by positivity : 0 < C/eps+1) hr
  have hlarge : C < eps*|r| := by
    have ht := mul_le_mul_of_nonneg_left hr heps.le
    rw [mul_add, mul_div_cancel₀ C heps.ne', mul_one] at ht
    linarith
  apply (mul_lt_mul_iff_right₀ hpos).mp
  exact (hh.trans_lt hlarge).trans_eq (mul_comm eps |r|)

end WP.V5.Spectral.FiniteCauchy
