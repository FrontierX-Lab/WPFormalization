import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedSaddleLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNegativeDerivative
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevEntireRatioCoefficient

/-! The derivatives of both original scalar branches decay on the same physical ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveKapaevActual PainleveGIKMActual
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology

abbrev kapaevOrderedDeformation (a : ℝ) : ℂ := -6 * (a : ℂ) ^ 2

private lemma right_ordered_parameter (a : ℝ) :
    rotationFactor (-1) * (kapaevScale * kapaevOrderedDeformation a) =
      (kapaevOrderedSaddleCoordinate a : ℂ) := by
  rw [negativeKapaev_scaled_parameter, rotationFactor_mul_ray]
  change WP.External.PainleveAnalytic.ray
    (-4 * Real.pi / 5 - 4 * Real.pi * ((-1 : ℤ) : ℝ) / 5)
    (kapaevOrderedSaddleCoordinate a) = _
  rw [show -4 * Real.pi / 5 - 4 * Real.pi * ((-1 : ℤ) : ℝ) / 5 = 0 by push_cast; ring]
  simp [WP.External.PainleveAnalytic.ray]

private lemma eventually_actual_base_positive_analytic :
    ∀ᶠ s : ℝ in atTop, AnalyticAt ℂ baseSolution (s : ℂ) := by
  let ε := Real.pi / 5
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε' : ε < 4 * Real.pi / 5 := by dsimp only [ε]; linarith [Real.pi_pos]
  obtain ⟨T, _, hh⟩ := baseSolution_sector_analytic ε hε hε'
  filter_upwards [eventually_gt_atTop T] with s hs
  exact hh (s : ℂ) (show (s : ℂ) ∈ WP.External.PainleveAnalytic.gikmSector 0 ε T from
    ⟨s, 0, hs, by dsimp only [ε]; norm_num; linarith [Real.pi_pos],
      by dsimp only [ε]; norm_num; linarith [Real.pi_pos], by simp [WP.External.PainleveAnalytic.ray]⟩)

private lemma tendsto_actual_base_positive_deriv :
    Tendsto (fun s : ℝ => deriv baseSolution (s : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hD⟩ := actual_base_rotated_derivative_bound_on_inner_sector 0
    (neg_nonpos.mpr Real.pi_pos.le) (by positivity)
  have hDecay : Tendsto (fun s : ℝ => C * (s ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0))).const_mul C
  have hError : Tendsto (fun s : ℝ => deriv baseSolution (s : ℂ) - 1 / (2 * branchRoot (s : ℂ)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
    filter_upwards [hD] with s hs
    change ‖deriv baseSolution (exp (I * ((0 : ℝ) : ℂ)) * (s : ℂ)) * exp (I * ((0 : ℝ) : ℂ)) -
      exp (I * ((((1 / 2 : ℝ) * 0 : ℝ)) : ℂ)) / (2 * branchRoot (s : ℂ))‖ ≤ _ at hs
    simpa using hs
  have hNorm : Tendsto (fun s : ℝ => ‖(s : ℂ)‖) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hs, id_eq]
  have hLead : Tendsto (fun s : ℝ => 1 / (2 * branchRoot (s : ℂ))) atTop (𝓝 0) := by
    have h := (tendsto_branchRoot_inverse_of_tendsto_norm hNorm).const_mul ((2 : ℂ)⁻¹)
    simpa only [mul_zero, one_div, mul_inv] using h
  simpa only [sub_add_cancel, zero_add] using hError.add hLead

theorem eventually_actualKapaevOrdered_regular :
    ∀ᶠ a : ℝ in atTop, kapaevOrderedDeformation a ∈ actualKapaevRegularSet 0 ∧
      kapaevOrderedDeformation a ∈ actualKapaevRegularSet (-1) := by
  obtain ⟨_, _, hLeft⟩ := actualKapaevY_negative_ray_bound
  filter_upwards [hLeft, kapaevOrderedSaddleCoordinate_tendsto.eventually
    eventually_actual_base_positive_analytic] with a ha hBase
  refine ⟨ha.1, ?_⟩
  change AnalyticAt ℂ (family (-1)) (kapaevScale * kapaevOrderedDeformation a)
  unfold family
  have hBase' : AnalyticAt ℂ baseSolution
      (rotationFactor (-1) * (kapaevScale * kapaevOrderedDeformation a)) := by
    rw [right_ordered_parameter]
    exact hBase
  exact analyticAt_const.mul (hBase'.comp (analyticAt_const.mul analyticAt_id))

theorem tendsto_actualKapaevOrdered_left_deriv :
    Tendsto (fun a : ℝ => deriv (actualKapaevY 0) (kapaevOrderedDeformation a)) atTop (𝓝 0) := by
  obtain ⟨C, _, hD⟩ := actualKapaevY_negative_ray_derivative_bound
  have h := tendsto_inv_atTop_zero.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hD (by simpa only [mul_zero] using h)

theorem tendsto_actualKapaevOrdered_right_deriv :
    Tendsto (fun a : ℝ => deriv (actualKapaevY (-1)) (kapaevOrderedDeformation a)) atTop (𝓝 0) := by
  let c := rotationFactor (-1)
  let k := kapaevScale
  have hd := (tendsto_actual_base_positive_deriv.comp kapaevOrderedSaddleCoordinate_tendsto)
    |>.const_mul (k ^ 3 * c ^ 3)
  apply (show Tendsto (fun a : ℝ => (k ^ 3 * c ^ 3) *
      deriv baseSolution (kapaevOrderedSaddleCoordinate a : ℂ)) atTop (𝓝 0) by
        simpa only [mul_zero, Function.comp_apply] using hd).congr'
  filter_upwards [eventually_actualKapaevOrdered_regular,
    kapaevOrderedSaddleCoordinate_tendsto.eventually eventually_actual_base_positive_analytic]
    with a ha hBase
  let x := kapaevOrderedDeformation a
  have hx : c * (k * x) = (kapaevOrderedSaddleCoordinate a : ℂ) := right_ordered_parameter a
  have hBase' : AnalyticAt ℂ baseSolution (c * (k * x)) := by rwa [hx]
  have hF : HasDerivAt (family (-1)) (c ^ 2 * (deriv baseSolution (c * (k * x)) * c)) (k * x) := by
    change HasDerivAt (fun z => c ^ 2 * baseSolution (c * z)) _ (k * x)
    simpa only [Function.comp_apply, mul_one] using
      ((hBase'.differentiableAt.hasDerivAt.comp (k * x)
        ((hasDerivAt_id (k * x)).const_mul c)).const_mul (c ^ 2))
  rw [actualKapaevY_deriv ha.2, hF.deriv, hx]
  dsimp only [k]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
