import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicTail
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The singular radial flux is identical at two actual negative
resolvent parameters, so their difference extends across the physical diagonal. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem nonnegative_ray_sdiff_zero : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext x
  simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩

/-- The radial derivative of the difference of two genuine free Green
kernels tends to zero on approaching the physical pole. -/
theorem free_green_difference_derivative_tendsto (s w : ℝ) (hs : 1 < s) (hw : 1 < w) :
    Tendsto (fun r : ℝ => deriv (freeHyperbolicGreenProfile (s : ℂ)) r -
      deriv (freeHyperbolicGreenProfile (w : ℂ)) r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let G (t r : ℝ) := freeHyperbolicGreenProfile (t : ℂ) r
  let B (t r : ℝ) := (Real.sinh r : ℂ) * deriv (G t) r
  let Q (r : ℝ) := B s r - B w r
  let lambdaS := (s : ℂ) * ((s : ℂ) - 1)
  let lambdaW := (w : ℂ) * ((w : ℂ) - 1)
  have hQ0 : Q 0 = 0 := by simp [Q,B]
  have hQlim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Q,B,G,sub_self] using
      (free_hyperbolic_green_profile_flux s hs).sub (free_hyperbolic_green_profile_flux w hw)
  have hQcont : ContinuousWithinAt Q (Ioi (0 : ℝ)) 0 := by
    unfold ContinuousWithinAt
    rw [hQ0]
    exact hQlim
  have hQpoint (r : ℝ) (hr : 0 < r) : HasDerivAt Q
      (lambdaS * ((Real.sinh r : ℂ) * G s r) - lambdaW * ((Real.sinh r : ℂ) * G w r)) r := by
    have hS := free_hyperbolic_green_profile_divergence (s : ℂ)
      (show 0 < (s : ℂ).re from zero_lt_one.trans hs) r hr
    have hW := free_hyperbolic_green_profile_divergence (w : ℂ)
      (show 0 < (w : ℂ).re from zero_lt_one.trans hw) r hr
    convert hS.sub hW using 1
    dsimp only [Q,B,G,lambdaS,lambdaW]
    ring
  have hQderiv : Tendsto (deriv Q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hS := tendsto_const_nhds (x := lambdaS) |>.mul (free_hyperbolic_green_density_zero s hs)
    have hW := tendsto_const_nhds (x := lambdaW) |>.mul (free_hyperbolic_green_density_zero w hw)
    have h := hS.sub hW
    simp only [mul_zero,sub_self] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hQpoint r hr).deriv.symm
  have hQat := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun r hr => (hQpoint r hr).differentiableAt.differentiableWithinAt)
    hQcont self_mem_nhdsWithin hQderiv
  have hSlope := hasDerivWithinAt_iff_tendsto_slope.mp hQat
  rw [nonnegative_ray_sdiff_zero] at hSlope
  have hSOver : Tendsto (fun r : ℝ => Q r / (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hSlope.congr'
    filter_upwards with r
    simp only [slope_def_module,hQ0,sub_zero,Complex.real_smul,Complex.ofReal_inv,
      div_eq_mul_inv,mul_comm]
  have hShD : HasDerivWithinAt Real.sinh (1 : ℝ) (Ici 0) 0 := by
    simpa only [Real.cosh_zero] using (Real.hasDerivAt_sinh 0).hasDerivWithinAt
  have hShSlope := hasDerivWithinAt_iff_tendsto_slope.mp hShD
  rw [nonnegative_ray_sdiff_zero] at hShSlope
  have hSh : Tendsto (fun r : ℝ => Real.sinh r / r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply hShSlope.congr'
    filter_upwards with r
    simp only [slope_def_module,Real.sinh_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hShC :
      Tendsto (fun r : ℝ => (Real.sinh r : ℂ) / (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.comp hSh
  have hDiv := hSOver.div hShC (one_ne_zero : (1 : ℂ) ≠ 0)
  simp only [div_one] at hDiv
  apply hDiv.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
  have hSH : (Real.sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hr').ne'
  change (Q r / (r : ℂ)) / ((Real.sinh r : ℂ) / (r : ℂ)) =
    deriv (G s) r - deriv (G w) r
  unfold Q B
  field_simp [hR,hSH]

/-- The original Green resolvent difference has a continuous extension
at the diagonal, with its nonzero-distance values intact. -/
theorem free_green_difference_continuous_diagonal (s w : ℝ) (hs : 1 < s) (hw : 1 < w) :
    ∃ c : ℂ, ContinuousOn (Function.update (fun r : ℝ =>
      freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c)
      (Ici 0) := by
  let G (t r : ℝ) := freeHyperbolicGreenProfile (t : ℂ) r
  let W (r : ℝ) := G s r - G w r
  let J (r : ℝ) := deriv (G s) r - deriv (G w) r
  let V := Function.update J 0 0
  have hJ (r : ℝ) (hr : 0 < r) : HasDerivAt W (J r) r := by
    have hS := free_hyperbolic_green_profile_hasDerivAt s r (zero_lt_one.trans hs) hr
    have hW := free_hyperbolic_green_profile_hasDerivAt w r (zero_lt_one.trans hw) hr
    exact hS.differentiableAt.hasDerivAt.sub hW.differentiableAt.hasDerivAt
  have hFluxCont (t : ℝ) (ht : 1 < t) (r : ℝ) (hr : 0 < r) :
      ContinuousAt (fun x : ℝ => deriv (G t) x) r := by
    have hFlux := (free_hyperbolic_green_profile_divergence (t : ℂ)
      (show 0 < (t : ℂ).re from zero_lt_one.trans ht) r hr).continuousAt
    have hSinh : ContinuousAt (fun x : ℝ => (Real.sinh x : ℂ)) r :=
      (Complex.continuous_ofReal.comp Real.continuous_sinh).continuousAt
    have hNe : (Real.sinh r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hr).ne'
    apply (hFlux.div hSinh hNe).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hx' : 0 < x := hx
    have hA : (Real.sinh x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hx').ne'
    exact (mul_div_cancel_left₀ _ hA).symm
  have hV : ContinuousOn V (Ici (0 : ℝ)) := by
    intro r hr
    by_cases h0 : r = 0
    · subst r
      apply continuousWithinAt_update_same.mpr
      rw [nonnegative_ray_sdiff_zero]
      exact free_green_difference_derivative_tendsto s w hs hw
    · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
      have hC : ContinuousWithinAt J (Ici 0) r :=
        ((hFluxCont s hs r hr').sub (hFluxCont w hw r hr')).continuousWithinAt
      apply hC.congr_of_eventuallyEq ?_ ?_
      · have hPos : Ioi (0 : ℝ) ∈ 𝓝[Ici 0] r :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hr')
        filter_upwards [hPos] with x hx
        exact Function.update_of_ne (mem_Ioi.mp hx).ne' _ _
      · exact Function.update_of_ne h0 _ _
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hInt : IntegrableOn V (uIcc (0 : ℝ) 1) := by
    rw [hu]
    exact (hV.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  let H (r : ℝ) := W 1 - ∫ t in r..(1 : ℝ), V t
  have hH : ContinuousOn H (Icc (0 : ℝ) 1) := by
    rw [← hu]
    exact continuousOn_const.sub (intervalIntegral.continuousOn_primitive_interval_left hInt)
  have hEq (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : W r = H r := by
    have hW : ContinuousOn W (Icc r 1) :=
      fun x hx => (hJ x (hr.trans_le hx.1)).continuousAt.continuousWithinAt
    have hF : ∀ x ∈ Ioo r 1, HasDerivAt W (V x) x := by
      intro x hx
      have hx' := hr.trans hx.1
      rw [show V x = J x from Function.update_of_ne hx'.ne' _ _]
      exact hJ x hx'
    have hI : IntervalIntegrable V volume r 1 :=
      (hInt.mono_set (by
        rw [hu,uIcc_of_le hr1]
        exact Icc_subset_Icc_left hr.le)).intervalIntegrable
    unfold H
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1 hW hF hI]
    abel
  refine ⟨H 0,?_⟩
  change ContinuousOn (Function.update W 0 (H 0)) (Ici 0)
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    apply continuousWithinAt_update_same.mpr
    rw [nonnegative_ray_sdiff_zero]
    have hNear : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
      have hBefore : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,hBefore] with x hx hx'
      exact ⟨(mem_Ioi.mp hx).le,(mem_Iio.mp hx').le⟩
    have hT : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) :=
      (hH 0 (by simp)).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear))
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin,hNear] with x hx hx'
    exact (hEq x hx hx'.2).symm
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hC : ContinuousWithinAt W (Ici 0) r := (hJ r hr').continuousAt.continuousWithinAt
    apply hC.congr_of_eventuallyEq ?_ ?_
    · have hPos : Ioi (0 : ℝ) ∈ 𝓝[Ici 0] r :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hr')
      filter_upwards [hPos] with x hx
      exact Function.update_of_ne (mem_Ioi.mp hx).ne' _ _
    · exact Function.update_of_ne hr0 _ _

end WP.V5.Spectral.SchulzeExact
