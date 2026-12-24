import Papers.WP.Proof.Spectral.Funnel.Energy.ModeCutoffRayleigh

/-! The local inhomogeneous energy inequality needed to localize operator
graph approximants in a fixed Fermi annulus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter

/-- The derivative of an inhomogeneous conjugated radial mode is controlled
locally by its own mass and the mass of the true operator image. The estimate
is uniform over every nonnegative radial potential. -/
theorem radial_graph_derivative_cutoff_estimate
    (v d : ℝ → ℂ) (q : ℝ → ℝ) (ζ : ℝ → ℝ)
    (hv : ContDiff ℝ 2 v) (hd : Continuous d) (hq : Continuous q)
    (hζ : ContDiff ℝ 1 ζ) (a b K : ℝ) (hab : a ≤ b)
    (hζa : ζ a = 0) (hζb : ζ b = 0)
    (hζbound : ∀ r ∈ Icc a b, |ζ r| ≤ 1)
    (hDζbound : ∀ r ∈ Icc a b, |deriv ζ r| ≤ K)
    (hq0 : ∀ r ∈ Icc a b, 0 ≤ q r)
    (hPDE : ∀ r ∈ Icc a b, deriv (deriv v) r = q r • v r - d r) :
    (∫ r in a..b, ζ r ^ 2 * ‖deriv v r‖ ^ 2) ≤
      (1+4*K^2) * (∫ r in a..b, ‖v r‖^2) + ∫ r in a..b, ‖d r‖^2 := by
  have hvD := hv.differentiable (by norm_num)
  have hζD := hζ.differentiable (by norm_num)
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv] at hv
  have hvD' := hv.2.2.differentiable (by simp)
  let F (r : ℝ) := (v r).re * (deriv v r).re + (v r).im * (deriv v r).im
  let M (r : ℝ) := ‖v r‖ ^ 2
  let W (r : ℝ) := ‖d r‖ ^ 2
  let P (r : ℝ) := ‖deriv v r‖ ^ 2
  let B (r : ℝ) := (v r).re * (d r).re + (v r).im * (d r).im
  let G (r : ℝ) := P r + q r * M r - B r
  let J (r : ℝ) := ζ r ^ 2 * G r + (2 * ζ r * deriv ζ r) * F r
  have hF (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt F (G r) r := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hvD r).hasDerivAt
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hvD r).hasDerivAt
    have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hvD' r).hasDerivAt
    have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hvD' r).hasDerivAt
    rw [hPDE r hr] at hre' him'
    have h := (hre.mul hre').add (him.mul him')
    change HasDerivAt F _ r at h
    convert h using 1
    simp only [G, P, M, B, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.sub_im, Function.comp_apply]
    ring
  have hJ (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt (fun x => ζ x ^ 2 * F x) (J r) r := by
    have h := (((hζD r).hasDerivAt).pow 2).mul (hF r hr)
    convert h using 1
    simp only [J, Pi.pow_apply]
    ring
  have hvC := hvD.continuous
  have hvC' := hvD'.continuous
  have hζC := hζ.continuous
  have hζC' := hζ.continuous_deriv (by simp)
  have hJcont : Continuous J := by dsimp only [J,G,P,M,B,F]; fun_prop
  have hZero : (∫ r in a..b, J r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hJ r (uIcc_of_le hab ▸ hr)) (hJcont.intervalIntegrable a b)]
    simp [hζa,hζb]
  let Q (r : ℝ) := ζ r ^ 2 * P r
  let H (r : ℝ) := 2 * J r + ((1+4*K^2)*M r + W r)
  have hUpper (r : ℝ) (hr : r ∈ Icc a b) : Q r ≤ H r := by
    have hSq : 0 ≤ ((ζ r * (deriv v r).re + 2 * deriv ζ r * (v r).re)^2 +
        (ζ r * (deriv v r).im + 2 * deriv ζ r * (v r).im)^2) +
      ζ r^2 * (((v r).re - (d r).re)^2 + ((v r).im - (d r).im)^2) +
      2 * (ζ r^2 * q r * M r) := by positivity [hq0 r hr]
    have heq : 2 * J r + (ζ r^2+4*(deriv ζ r)^2)*M r + ζ r^2*W r - Q r =
      ((ζ r * (deriv v r).re + 2 * deriv ζ r * (v r).re)^2 +
        (ζ r * (deriv v r).im + 2 * deriv ζ r * (v r).im)^2) +
        ζ r^2 * (((v r).re - (d r).re)^2 + ((v r).im - (d r).im)^2) +
        2 * (ζ r^2 * q r * M r) := by
      simp only [Q,J,G,F,B,M,P,W, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [← heq] at hSq
    have h1 : ζ r^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hζbound r hr) 2
    have h2 : (deriv ζ r)^2 ≤ K^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDζbound r hr) 2
    have hM := mul_le_mul_of_nonneg_right (show ζ r^2+4*(deriv ζ r)^2 ≤ 1+4*K^2 by linarith)
      (sq_nonneg ‖v r‖)
    have hW := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖d r‖)
    change _ ≤ 2 * J r + ((1+4*K^2)*M r + W r)
    dsimp only [M,W] at hSq ⊢
    nlinarith only [hSq,hM,hW]
  have hQcont : Continuous Q := by dsimp only [Q,P]; fun_prop
  have hMcont : Continuous M := hvC.norm.pow 2
  have hWcont : Continuous W := hd.norm.pow 2
  have hHcont : Continuous H := by dsimp only [H]; fun_prop
  calc
    _ ≤ ∫ r in a..b, H r := intervalIntegral.integral_mono_on hab
      (hQcont.intervalIntegrable a b) (hHcont.intervalIntegrable a b) hUpper
    _ = _ := by
      have hj : IntervalIntegrable (fun r => 2 * J r) volume a b :=
        (hJcont.const_mul (2 : ℝ)).intervalIntegrable a b
      have hm : IntervalIntegrable (fun r => (1+4*K^2)*M r) volume a b :=
        (hMcont.const_mul (1+4*K^2)).intervalIntegrable a b
      have hw : IntervalIntegrable W volume a b := hWcont.intervalIntegrable a b
      change (∫ r in a..b, 2 * J r + ((1+4*K^2)*M r + W r)) = _
      rw [intervalIntegral.integral_add hj (hm.add hw), intervalIntegral.integral_const_mul,
        hZero, mul_zero, zero_add, intervalIntegral.integral_add hm hw, intervalIntegral.integral_const_mul]

end WP.V5.Spectral.FunnelModes
