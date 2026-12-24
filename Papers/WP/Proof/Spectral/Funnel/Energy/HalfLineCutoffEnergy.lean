import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLineComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform Caccioppoli inequality for the conjugated funnel modes. The
coefficient depends only on the width of the cutoff and not on the mode. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes
open Set MeasureTheory Filter

/-- The one-dimensional cutoff energy estimate, with a piecewise linear
rise on the finite interval and no artificial boundary condition at infinity. -/
theorem halfLine_derivative_cutoff_estimate
    (v : ℝ → ℂ) (q : ℝ → ℝ) (a k l : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v)) (hqcont : Continuous q)
    (hq : ∀ x ≥ a, k ^ 2 ≤ q x) (hODE : ∀ x ≥ a, deriv (deriv v) x = q x • v x)
    (hL2 : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi a))
    (hD2 : IntegrableOn (fun r => ‖deriv v r‖ ^ 2) (Ioi a)) :
    (∫ r in Ioi (a + l), ‖deriv v r‖ ^ 2) ≤ l⁻¹ ^ 2 * ∫ r in Ioi a, ‖v r‖ ^ 2 := by
  let b := a + l
  let F (x : ℝ) := (v x).re * (deriv v x).re + (v x).im * (deriv v x).im
  let D (x : ℝ) := ‖deriv v x‖ ^ 2
  let M (x : ℝ) := ‖v x‖ ^ 2
  let G (x : ℝ) := D x + q x * M x
  have hF (x : ℝ) (hx : a ≤ x) : HasDerivAt F (G x) x := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
    have hr' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv' x).hasDerivAt
    have hi' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hv' x).hasDerivAt
    rw [hODE x hx] at hr' hi'
    have h := (hr.mul hr').add (hi.mul hi')
    change HasDerivAt F _ x at h
    convert h using 1
    simp only [G, D, M, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Function.comp_apply]
    ring
  have hMassDeriv (x : ℝ) : HasDerivAt M (2 * F x) x := by
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hv x).hasDerivAt
    have h := (hr.pow 2).add (hi.pow 2)
    have he : M = fun x => ((v x).re ^ 2 + (v x).im ^ 2) := by
      funext x
      rw [show M x = ‖v x‖ ^ 2 from rfl, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    change HasDerivAt (fun y => (v y).re ^ 2 + (v y).im ^ 2) _ _ at h
    rw [← he] at h
    convert h using 1
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, F, Function.comp_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    ring
  have hFcont : Continuous F := by
    have hvC := hv.continuous
    have hv'C := hv'.continuous
    dsimp only [F]
    fun_prop
  have hGcont : Continuous G := (hv'.continuous.norm.pow _).add
    (hqcont.mul (hv.continuous.norm.pow _))
  have hGge (x : ℝ) (hx : a ≤ x) : D x ≤ G x :=
    le_add_of_nonneg_right (mul_nonneg ((sq_nonneg k).trans (hq x hx)) (sq_nonneg _))
  have hMono : MonotoneOn F (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) hFcont.continuousOn
    · intro x hx
      have hxa : a ≤ x := interior_subset hx
      exact (hF x hxa).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxa : a ≤ x := interior_subset hx
      rw [(hF x hxa).deriv]
      exact (sq_nonneg _).trans (hGge x hxa)
  have hDecay := halfLine_mode_exponential_decay v q a k hk hv hv' hq hODE hL2
  have hFnonpos (x : ℝ) (hx : a ≤ x) : F x ≤ 0 := by
    have hNorm : ‖v (x + 1)‖ ≤ ‖v x‖ := by
      refine (hDecay x hx (x + 1) (by linarith)).trans ?_
      have he : Real.exp (-k * (x + 1 - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right he (norm_nonneg (v x))
    have hSq : M (x + 1) ≤ M x := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    have hMdiff : Differentiable ℝ M := fun y => (hMassDeriv y).differentiableAt
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope M (show x < x + 1 by linarith)
      hMdiff.continuous.continuousOn hMdiff.differentiableOn
    rw [(hMassDeriv y).deriv, show x + 1 - x = 1 by ring, div_one] at he
    have hLe := hMono hx (hx.trans hy.1.le) hy.1.le
    linarith
  let ζ (x : ℝ) := (x - a) * l⁻¹
  let J (x : ℝ) := ζ x ^ 2 * G x + (2 * ζ x * l⁻¹) * F x
  have hJ (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun y => ζ y ^ 2 * F y) (J x) x := by
    have hz : HasDerivAt ζ l⁻¹ x := by
      simpa only [ζ, id_eq, one_mul] using ((hasDerivAt_id x).sub_const a).mul_const l⁻¹
    have h := (hz.pow 2).mul (hF x hx)
    change HasDerivAt (fun y => ζ y ^ 2 * F y) _ x at h
    convert h using 1
    simp [J]
    ring
  have hJcont : Continuous J := by dsimp only [J, ζ]; fun_prop
  have hJlower (x : ℝ) (hx : a ≤ x) : -(l⁻¹ ^ 2 * M x) ≤ J x := by
    have hE : 0 ≤ ζ x ^ 2 * (q x * M x) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg ((sq_nonneg k).trans (hq x hx)) (sq_nonneg _))
    have hs : 0 ≤ (ζ x * (deriv v x).re + l⁻¹ * (v x).re) ^ 2 +
        (ζ x * (deriv v x).im + l⁻¹ * (v x).im) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he : J x + l⁻¹ ^ 2 * M x =
        ζ x ^ 2 * (q x * M x) +
          ((ζ x * (deriv v x).re + l⁻¹ * (v x).re) ^ 2 +
            (ζ x * (deriv v x).im + l⁻¹ * (v x).im) ^ 2) := by
      simp only [J, G, D, M, F, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    linarith
  have hab : a ≤ b := by dsimp [b]; linarith
  have hJft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun x hx => hJ x ((Set.uIcc_of_le hab ▸ hx).1)) (hJcont.intervalIntegrable a b)
  have hζa : ζ a = 0 := by simp [ζ]
  have hζb : ζ b = 1 := by
    dsimp only [ζ, b]
    rw [add_sub_cancel_left, mul_inv_cancel₀ hl.ne']
  rw [hζa, hζb] at hJft
  simp only [one_pow, one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, sub_zero] at hJft
  have hBoundF : -F b ≤ l⁻¹ ^ 2 * ∫ r in Ioi a, M r := by
    have hLoc : (∫ r in a..b, -(l⁻¹ ^ 2 * M r)) ≤ ∫ r in a..b, J r := by
      have hLower : Continuous (fun r => -(l⁻¹ ^ 2 * M r)) :=
        (continuous_const.mul (hv.continuous.norm.pow 2)).neg
      apply intervalIntegral.integral_mono_on hab (hLower.intervalIntegrable a b)
        (hJcont.intervalIntegrable a b)
      exact fun x hx => hJlower x hx.1
    rw [hJft, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hLoc
    have hMass : (∫ r in a..b, M r) ≤ ∫ r in Ioi a, M r := by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        (Eventually.of_forall fun x => sq_nonneg ‖v x‖) hL2
    exact (neg_le.mp hLoc).trans (mul_le_mul_of_nonneg_left hMass (sq_nonneg _))
  have hDcont : Continuous D := hv'.continuous.norm.pow _
  have hFinite (x : ℝ) (hx : b ≤ x) : (∫ r in b..x, D r) ≤ -F b := by
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := b) (b := x) (fun r hr => hF r (hab.trans ((Set.uIcc_of_le hx ▸ hr).1)))
      (hGcont.intervalIntegrable b x)
    have hmono : (∫ r in b..x, D r) ≤ (∫ r in b..x, G r) :=
      intervalIntegral.integral_mono_on hx (hDcont.intervalIntegrable b x)
      (hGcont.intervalIntegrable b x) (fun r hr => hGge r (hab.trans hr.1))
    rw [hFT] at hmono
    linarith [hFnonpos x (hab.trans hx)]
  have hTail : IntegrableOn D (Ioi b) := hD2.mono_set (Ioi_subset_Ioi hab)
  have hlim := intervalIntegral_tendsto_integral_Ioi b hTail (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hTailEnergy : (∫ r in Ioi b, D r) ≤ -F b :=
    le_of_tendsto hlim ((eventually_ge_atTop b).mono fun x hx => hFinite x hx)
  exact hTailEnergy.trans hBoundF

end WP.V5.Spectral.FunnelModes
