import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNegativeParameter
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPrincipalPhaseInverse
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy estimates for the algebraic residual of the same actual
Painlevé solution on the rotated negative deformation ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Filter Metric Set
open WP.External.PainleveAnalytic WP.HigherOrder
open PainleveGIKMActual PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology

private def negativeRayAngle : ℝ := -4 * Real.pi / 5

private def fixedRayRotation (θ : ℝ) : ℂ := exp (I * (θ : ℂ))

private def fixedRayLeadingPhase (θ : ℝ) : ℂ := exp (I * (((1 / 2 : ℝ) * θ : ℝ) : ℂ))

private abbrev negativeRayRotation := fixedRayRotation negativeRayAngle

private abbrev negativeRayLeadingPhase := fixedRayLeadingPhase negativeRayAngle

private def rotatedAlgebraicResidual (θ : ℝ) (w : ℂ) : ℂ :=
  baseSolution (fixedRayRotation θ * w) - fixedRayLeadingPhase θ * branchRoot w

private lemma rotated_eq_ray (θ : ℝ) (w : ℂ) :
    fixedRayRotation θ * w = ray (θ + arg w) ‖w‖ := by
  unfold fixedRayRotation ray
  rw [ofReal_add, mul_add, exp_add]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
  ring_nf

private lemma branchRoot_eq_polar {w : ℂ} (hw : w ≠ 0) :
    branchRoot w = ((‖w‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      exp (I * (((1 / 2 : ℝ) * arg w : ℝ) : ℂ)) := by
  unfold branchRoot
  rw [cpow_def_of_ne_zero hw, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), ofReal_exp,
    ← exp_add]
  congr 1
  push_cast
  ring

private lemma rotated_residual_eq (θ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    rotatedAlgebraicResidual θ w =
      baseSolution (ray (θ + arg w) ‖w‖) -
        algebraicPolynomial zeroInstantonCoefficient 0 ‖w‖ (θ + arg w) := by
  rw [rotatedAlgebraicResidual, rotated_eq_ray, branchRoot_eq_polar hw]
  unfold fixedRayLeadingPhase
  norm_num [algebraicPolynomial, polarPower]
  rw [← mul_assoc, mul_comm (exp _) (_ : ℂ), mul_assoc, ← exp_add]
  congr 3
  ring

private lemma argument_small_near_one :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ {w : ℂ}, w ∈ ball 1 ρ → |arg w| < Real.pi / 10 := by
  have hslit : (1 : ℂ) ∈ slitPlane := Or.inl (by norm_num)
  obtain ⟨r, hr, hBound⟩ := (Metric.continuousAt_iff.mp (continuousAt_arg hslit))
    (Real.pi / 10) (by positivity)
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  intro w hw
  have hdist : dist w (1 : ℂ) < r := (mem_ball.mp hw).trans_le (min_le_left _ _)
  simpa only [dist_eq_norm, Real.norm_eq_abs, arg_one, sub_zero] using hBound hdist

private lemma scaled_disk_geometry {s ρ : ℝ} (hs : 0 < s) (hρ : ρ ≤ 1 / 2)
    {w : ℂ} (hw : w ∈ ball (s : ℂ) (ρ * s)) :
    ((s⁻¹ : ℝ) : ℂ) * w ∈ ball 1 ρ ∧ w ∈ slitPlane ∧ s / 2 < ‖w‖ := by
  have hdist : ‖w - (s : ℂ)‖ < ρ * s := by
    simpa only [mem_ball, dist_eq_norm] using hw
  have hs₀ : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  constructor
  · have he : ((s⁻¹ : ℝ) : ℂ) * w - 1 = ((s⁻¹ : ℝ) : ℂ) * (w - (s : ℂ)) := by
      rw [ofReal_inv, mul_sub, inv_mul_cancel₀ hs₀]
    rw [mem_ball, dist_eq_norm, he, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hs).mpr hdist
  · have hHalf := mul_le_mul_of_nonneg_right hρ hs.le
    have hRe := (abs_re_le_norm (w - (s : ℂ))).trans_lt hdist
    rw [sub_re, ofReal_re] at hRe
    have hnorm := norm_sub_norm_le (s : ℂ) w
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs, abs_of_pos hs] at hnorm
    exact ⟨Or.inl (by linarith [neg_lt_of_abs_lt hRe]), by linarith⟩

/-- The differentiated original algebraic bound on a closed inner sector. -/
theorem actual_base_rotated_derivative_bound_on_inner_sector (θ : ℝ)
    (hloθ : -Real.pi ≤ θ) (hhiθ : θ ≤ Real.pi / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ‖deriv baseSolution (fixedRayRotation θ * (s : ℂ)) * fixedRayRotation θ -
        fixedRayLeadingPhase θ / (2 * branchRoot (s : ℂ))‖ ≤ C * (s ^ 3)⁻¹ := by
  let ε := Real.pi / 10
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεπ : ε < 4 * Real.pi / 5 := by dsimp [ε]; linarith [Real.pi_pos]
  obtain ⟨D, R, hD, hR, hAlg⟩ := baseSolution_fixed_algebraic_zero ε hε hεπ
  obtain ⟨S, hS, hAn⟩ := baseSolution_sector_analytic ε hε hεπ
  obtain ⟨ρ, hρ, hρ', hArg⟩ := argument_small_near_one
  refine ⟨8 * D / ρ, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * max R S)] with s hs
  have hs₀ : 0 < s := by linarith [le_max_left R S]
  let r := ρ * s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let U : Set ℂ := ball (s : ℂ) (ρ * s)
  have hsub : closedBall (s : ℂ) r ⊆ U := by
    intro z hz
    rw [mem_closedBall] at hz
    exact mem_ball.mpr (hz.trans_lt (by dsimp [r]; nlinarith [mul_pos hρ hs₀]))
  have hgeo (w : ℂ) (hw : w ∈ U) : w ∈ slitPlane ∧ s / 2 < ‖w‖ ∧
      -6 * Real.pi / 5 + ε < θ + arg w ∧
      θ + arg w < 2 * Real.pi / 5 - ε := by
    obtain ⟨hscaled, hslit, hsize⟩ := scaled_disk_geometry hs₀ hρ' hw
    have ha := hArg hscaled
    rw [arg_real_mul w (inv_pos.mpr hs₀)] at ha
    refine ⟨hslit, hsize, ?_, ?_⟩
    · dsimp only [ε]
      linarith only [neg_lt_of_abs_lt ha, hloθ]
    · dsimp only [ε]
      linarith only [lt_of_abs_lt ha, hhiθ]
  have hbase (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ baseSolution (fixedRayRotation θ * w) := by
    obtain ⟨_, hsize, hlo, hhi⟩ := hgeo w hw
    apply hAn
    exact ⟨‖w‖, θ + arg w, by linarith [le_max_right R S],
      by simpa using hlo, by simpa using hhi, rotated_eq_ray θ w⟩
  have hdiff (w : ℂ) (hw : w ∈ U) : HasDerivAt (rotatedAlgebraicResidual θ)
      (deriv baseSolution (fixedRayRotation θ * w) * fixedRayRotation θ -
        fixedRayLeadingPhase θ * (1 / (2 * branchRoot w))) w := by
    unfold rotatedAlgebraicResidual
    simpa only [Function.comp_def, mul_one, Pi.sub_def] using
      (((hbase w hw).differentiableAt.hasDerivAt.comp w
      ((hasDerivAt_id w).const_mul (fixedRayRotation θ))).sub
        ((branchRoot_hasDerivAt (hgeo w hw).1).const_mul (fixedRayLeadingPhase θ)))
  have hhol : DifferentiableOn ℂ (rotatedAlgebraicResidual θ) U :=
    fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt
  have hbound (w : ℂ) (hw : w ∈ sphere (s : ℂ) r) :
      ‖rotatedAlgebraicResidual θ w‖ ≤ 4 * D * (s ^ 2)⁻¹ := by
    obtain ⟨hslit, hsize, hlo, hhi⟩ := hgeo w (hsub (sphere_subset_closedBall hw))
    rw [rotated_residual_eq θ (slitPlane_ne_zero hslit)]
    have ha := hAlg ‖w‖ (θ + arg w) (by linarith [le_max_left R S]) hlo.le hhi.le
    have hi := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s / 2) hsize.le
      (by norm_num : (-2 : ℝ) ≤ 0)
    norm_num at ha hi
    refine ha.trans ((mul_le_mul_of_nonneg_left hi hD.le).trans_eq ?_)
    field_simp [hs₀.ne']
    ring
  have hD' := norm_cderiv_le hr hbound
  have hCenter := hdiff (s : ℂ) (hsub (mem_closedBall_self hr.le))
  rw [cderiv_eq_deriv isOpen_ball hhol hr hsub, hCenter.deriv,
    mul_one_div] at hD'
  refine hD'.trans_eq ?_
  dsimp [r]
  field_simp [hρ.ne', hs₀.ne']
  ring

/-- The derivative bound on the literal negative deformation ray. -/
theorem actual_base_rotated_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ‖deriv baseSolution (negativeRayRotation * (s : ℂ)) * negativeRayRotation -
        negativeRayLeadingPhase / (2 * branchRoot (s : ℂ))‖ ≤ C * (s ^ 3)⁻¹ :=
  actual_base_rotated_derivative_bound_on_inner_sector negativeRayAngle
    (by unfold negativeRayAngle; linarith [Real.pi_pos])
    (by unfold negativeRayAngle; linarith [Real.pi_pos])

/-- The derivative which occurs in the original spectral coefficient is
of order a⁻¹ along the literal negative deformation ray. -/
theorem actualKapaevY_negative_ray_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      ‖deriv (actualKapaevY 0) (-6 * (a : ℂ) ^ 2)‖ ≤ C * a⁻¹ := by
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have h6r : 0 < 6 * r := mul_pos (by norm_num) hr
  let s (a : ℝ) := 6 * r * a ^ 2
  have hT : Tendsto s atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop h6r
  obtain ⟨D, hD, hBound⟩ := actual_base_rotated_derivative_bound
  obtain ⟨_, _, hRegular⟩ := actualKapaevY_negative_ray_bound
  have hNorm : 0 < ‖kapaevScale‖ := norm_pos_iff.mpr kapaevScale_ne_zero
  let C := ‖kapaevScale‖ ^ 3 * (D * ((6 * r) ^ 3)⁻¹ + (2 * Real.sqrt (6 * r))⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hT.eventually hBound, hRegular] with a ha hB hReg
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hs : 0 < s a := mul_pos h6r (sq_pos_of_pos ha₀)
  have hex : kapaevScale * (-6 * (a : ℂ) ^ 2) = negativeRayRotation * (s a : ℂ) := by
    rw [negativeKapaev_scaled_parameter]
    unfold ray negativeRayRotation fixedRayRotation negativeRayAngle
    change (s a : ℂ) * _ = _ * (s a : ℂ)
    exact mul_comm _ _
  have hq : ‖negativeRayRotation‖ = 1 := by
    simp [negativeRayRotation, fixedRayRotation, norm_exp, Complex.mul_re]
  have hb : ‖negativeRayLeadingPhase‖ = 1 := by
    simp [negativeRayLeadingPhase, fixedRayLeadingPhase, norm_exp, Complex.mul_re]
  have hroot : branchRoot (s a : ℂ) = (Real.sqrt (s a) : ℂ) := by
    rw [← show (Real.sqrt (s a) : ℂ) ^ 2 = (s a : ℂ) by
      exact_mod_cast Real.sq_sqrt hs.le]
    exact branchRoot_square_of_re_pos (by simpa using Real.sqrt_pos.mpr hs)
  have hSqrt : Real.sqrt (s a) = Real.sqrt (6 * r) * a := by
    dsimp [s]
    rw [Real.sqrt_mul h6r.le, Real.sqrt_sq ha₀.le]
  have hterm : ‖negativeRayLeadingPhase / (2 * branchRoot (s a : ℂ))‖ =
      (2 * Real.sqrt (6 * r))⁻¹ * a⁻¹ := by
    rw [norm_div, hb, hroot, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hSqrt, one_div, ← mul_assoc, mul_inv]
    norm_num
  have ha₆ : a ≤ a ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ ha (by decide : 1 ≤ (6 : ℕ))
  have hPow : D * ((s a) ^ 3)⁻¹ ≤ (D * ((6 * r) ^ 3)⁻¹) * a⁻¹ := by
    rw [show (s a) ^ 3 = (6 * r) ^ 3 * a ^ 6 by dsimp [s]; ring,
      mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha₀ ha₆) (by positivity)
  have hbase :
      ‖deriv baseSolution (negativeRayRotation * (s a : ℂ))‖ ≤
        (D * ((6 * r) ^ 3)⁻¹ + (2 * Real.sqrt (6 * r))⁻¹) * a⁻¹ := by
    have he : ‖deriv baseSolution (negativeRayRotation * (s a : ℂ))‖ =
        ‖deriv baseSolution (negativeRayRotation * (s a : ℂ)) * negativeRayRotation‖ := by
      rw [norm_mul, hq, mul_one]
    rw [he]
    calc
      _ ≤ ‖deriv baseSolution (negativeRayRotation * (s a : ℂ)) * negativeRayRotation -
          negativeRayLeadingPhase / (2 * branchRoot (s a : ℂ))‖ +
        ‖negativeRayLeadingPhase / (2 * branchRoot (s a : ℂ))‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (_ - negativeRayLeadingPhase / (2 * branchRoot (s a : ℂ)))
              (negativeRayLeadingPhase / (2 * branchRoot (s a : ℂ)))
      _ ≤ _ := by
        rw [add_mul, hterm]
        exact add_le_add (hB.trans hPow) le_rfl
  rw [actualKapaevY_deriv hReg.1, family_zero, hex, norm_mul, norm_pow]
  simpa only [C, mul_assoc] using
    mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ ‖kapaevScale‖ ^ 3)

end WP.Analysis.PainleveKapaevActual
