import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.StripDecay

/-! Actual choice of the finite deformation contour, with the original
infinite tails retained. No arbitrary uniform Fourier bound is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter Metric CriticalCountProof ShiftedFourier ActualResolvent ModelCauchy
open scoped _root_.Topology

lemma source_multiplier_half (b : HuangBump) : sourceMultiplierF b (1/2 : ℂ)=1 := by
  rw [source_multiplier_laplace]
  simp only [sub_self, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal,
    bump_convolution_integral_one, Complex.ofReal_one]

lemma source_deformation_real_part (b : HuangBump) (q : ℝ) (hq : 1 < q) :
    ∃ sigma0 : ℝ, 1/2 < sigma0 ∧ sigma0 < 1 ∧
      (sourceMultiplierF b (sigma0 : ℂ)).re < q := by
  have hc : Continuous (fun t : ℝ => (sourceMultiplierF b (t : ℂ)).re) :=
    Complex.continuous_re.comp ((source_multiplier_entire b).continuousOn.comp_continuous
      Complex.continuous_ofReal (fun _ => mem_univ _))
  have he := (Metric.continuousAt_iff.mp (hc.continuousAt (x := (1/2 : ℝ)))) (q-1) (sub_pos.mpr hq)
  obtain ⟨r,hr,hh⟩ := he
  let d : ℝ := min r (1/2)/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdr : d < r := by
    have hh := min_le_left r (1/2 : ℝ)
    dsimp [d]
    linarith
  have hd1 : d < 1/2 := by
    have hh := min_le_right r (1/2 : ℝ)
    dsimp [d]
    linarith
  refine ⟨1/2+d, by linarith, by linarith, ?_⟩
  have hdist : dist (1/2+d : ℝ) (1/2) < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    exact hdr
  have hval := hh hdist
  rw [show (((1/2 : ℝ) : ℂ))=(1/2 : ℂ) by push_cast; rfl,
    source_multiplier_half, Complex.one_re, Real.dist_eq] at hval
  have hv := (le_abs_self ((sourceMultiplierF b ((1/2+d : ℝ) : ℂ)).re-1)).trans_lt hval
  linarith

/-- A SINGLE height works on both horizontal segments and both ORIGINAL
infinite tails; the new vertical line is small at EVERY height. -/
theorem source_deformation_contour_small (b : HuangBump) (q sigma : ℝ)
    (hq : 1 < q) (hsigma : 1 < sigma) :
    ∃ sigma0 R : ℝ, 1/2 < sigma0 ∧ sigma0 < 1 ∧ 0 < R ∧
      (∀ r : ℝ, ‖sourceMultiplierF b ((sigma0 : ℂ)-Complex.I*(r : ℂ))‖ < q) ∧
      (∀ x ∈ Icc sigma0 sigma, ∀ r : ℝ, |r|=R →
        ‖sourceMultiplierF b ((x : ℂ)-Complex.I*(r : ℂ))‖ < q) ∧
      (∀ r : ℝ, R ≤ |r| →
        ‖sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))‖ < q) := by
  obtain ⟨sigma0,h0,h01,hF0⟩ := source_deformation_real_part b q hq
  obtain ⟨R,hR,hbound⟩ := actual_finite_strip_small b sigma0 sigma q (by linarith)
  refine ⟨sigma0,R,h0,h01,hR,?_,?_,?_⟩
  · intro r
    exact ((actual_source_multiplier_vertical_bound b sigma0).2.2.2 r).trans_lt hF0
  · intro x hx r hr
    exact hbound x r hx hr.ge
  · intro r hr
    exact hbound sigma r ⟨by linarith,le_rfl⟩ hr

end WP.V5.Spectral.FiniteCauchy
