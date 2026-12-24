import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicTail

/-! Green inversion for bounded radial averages, including the
noncompact lifts of original quotient tests. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem bounded_darboux_derivative (φ Lφ : ℝ → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hL : ContinuousOn Lφ (Ici 0)) (M : ℝ)
    (hM : ∀ r ≥ 0, ‖Lφ r‖ ≤ M)
    (hForcing : ∀ r > (0 : ℝ),
      HasDerivAt (fun r : ℝ => (Real.sinh r : ℂ) * deriv φ r)
        (-((Real.sinh r : ℂ) * Lφ r)) r) (r : ℝ) (hr : 0 < r) :
    ‖deriv φ r‖ ≤ M := by
  let F (q : ℝ) := (Real.sinh q : ℂ) * deriv φ q
  let f (q : ℝ) := -((Real.sinh q : ℂ) * Lφ q)
  have hSinh : Continuous (fun q : ℝ => (Real.sinh q : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sinh
  have hF : Continuous F := hSinh.mul (hφ.continuous_deriv (by norm_num))
  have hF₀ : F 0 = 0 := by simp [F]
  have hCont : ContinuousOn f (Icc 0 r) :=
    ((hSinh.continuousOn.mul hL).neg).mono Icc_subset_Ici_self
  have hInt : IntervalIntegrable f volume 0 r := hCont.intervalIntegrable_of_Icc hr.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hF.continuousOn
    (fun q hq => hForcing q hq.1) hInt
  rw [hF₀,sub_zero] at hFTC
  have hNorm (q : ℝ) (hq : 0 ≤ q) : ‖f q‖ = Real.sinh q * ‖Lφ q‖ := by
    rw [show f q = -((Real.sinh q : ℂ) * Lφ q) by rfl,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hq)]
  have hIntSinh : IntervalIntegrable Real.sinh volume 0 r :=
    Real.continuous_sinh.intervalIntegrable _ _
  have hSinhIntegral : (∫ q in (0 : ℝ)..r, Real.sinh q) = Real.cosh r - 1 := by
    simpa only [Real.cosh_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun q _ => Real.hasDerivAt_cosh q) hIntSinh)
  have hB := intervalIntegral.integral_mono_on hr.le hInt.norm (hIntSinh.mul_const M)
    (fun q hq => by
      rw [hNorm q hq.1]
      exact mul_le_mul_of_nonneg_left (hM q hq.1) (Real.sinh_nonneg_iff.mpr hq.1))
  have hE : Real.cosh r - 1 ≤ Real.sinh r := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h := Real.exp_le_exp.mpr (show -r ≤ 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hFB : ‖F r‖ ≤ Real.sinh r * M := calc
    _ = ‖∫ q in (0 : ℝ)..r, f q‖ := by rw [hFTC]
    _ ≤ ∫ q in (0 : ℝ)..r, ‖f q‖ := intervalIntegral.norm_integral_le_integral_norm hr.le
    _ ≤ ∫ q in (0 : ℝ)..r, Real.sinh q * M := hB
    _ = (Real.cosh r - 1) * M := by rw [intervalIntegral.integral_mul_const,hSinhIntegral]
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hMp
  have hSr : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rw [show F r = (Real.sinh r : ℂ) * deriv φ r by rfl, norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hSr.le] at hFB
  exact le_of_mul_le_mul_left hFB hSr

/-- The free radial Green identity for globally bounded tests and
bounded continuous source, with the derivative bound supplied by
the actual weighted Darboux equation. -/
theorem free_hyperbolic_radial_green_bounded_test (s : ℝ) (hs : 1 < s) (φ Lφ : ℝ → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hL : ContinuousOn Lφ (Ici 0))
    (M N : ℝ) (hM : ∀ r ≥ 0, ‖φ r‖ ≤ M) (hN : ∀ r ≥ 0, ‖Lφ r‖ ≤ N)
    (hForcing : ∀ r > (0 : ℝ),
      HasDerivAt (fun r : ℝ => (Real.sinh r : ℂ) * deriv φ r)
        (-((Real.sinh r : ℂ) * Lφ r)) r) :
    (∫ r in Ioi (0 : ℝ), (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r *
      (Lφ r + ((s : ℂ) * ((s : ℂ) - 1)) * φ r)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) * φ 0 := by
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let S (r : ℝ) := (Real.sinh r : ℂ)
  let P (r : ℝ) := S r * G r
  let J (r : ℝ) := Lφ r + c * φ r
  let W (r : ℝ) := (S r * deriv G r) * φ r - G r * (S r * deriv φ r)
  let Λ := -((2 * Real.pi : ℝ) : ℂ)⁻¹ * φ 0
  let W₀ := Function.update W 0 Λ
  have hsRe : 0 < ((s : ℝ) : ℂ).re := zero_lt_one.trans hs
  have hφD := hφ.differentiable (by norm_num)
  have hφDeriv := hφ.continuous_deriv (by norm_num)
  have hDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt W (P r * J r) r := by
    have hGDiff : DifferentiableAt ℝ G r :=
      (free_hyperbolic_green_profile_hasDerivAt s r (zero_lt_one.trans hs) hr).differentiableAt
    have h := ((free_hyperbolic_green_profile_divergence (s : ℂ) hsRe r hr).mul
      (hφD r).hasDerivAt).sub (hGDiff.hasDerivAt.mul (hForcing r hr))
    convert h using 1
    dsimp only [P,J,S,c,G]
    ring
  have hDeriv₀ (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt W₀ (P r * J r) r := by
    apply (hDeriv r hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact Function.update_of_ne hx.ne' _ _
  have hNear : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by
    have hL₀ := (free_hyperbolic_green_profile_flux s hs).mul
      (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hR₀ := (free_hyperbolic_green_density_zero s hs).mul
      (hφDeriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hRearrange (r : ℝ) : (S r * G r) * deriv φ r = G r * (S r * deriv φ r) := by ring
    simpa only [W,Λ,G,S,hRearrange,zero_mul,sub_zero] using hL₀.sub hR₀
  have hC₀ : ContinuousWithinAt W₀ (Ici (0 : ℝ)) (0 : ℝ) := by
    apply continuousWithinAt_update_same.mpr
    have hSet : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      constructor
      · exact fun hx => lt_of_le_of_ne hx.1 (Ne.symm hx.2)
      · intro hx
        have hp : 0 < x := mem_Ioi.mp hx
        exact ⟨mem_Ici.mpr hp.le, by simpa only [mem_singleton_iff] using hp.ne'⟩
    rw [hSet]
    exact hNear
  have hInf : Tendsto W₀ atTop (𝓝 0) := by
    obtain ⟨C,hC,hB⟩ := free_hyperbolic_green_density_and_flux_tail s hs
    have hArg : Tendsto (fun r : ℝ => (1 - s) * r) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hs)
    have hLim : Tendsto (fun r : ℝ => (M + N) * C * Real.exp ((1 - s) * r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp hArg).const_mul ((M + N) * C)
    refine squeeze_zero_norm' ?_ hLim
    filter_upwards [eventually_ge_atTop (Real.log 4)] with r hr
    have hp : 0 < r := (Real.log_pos (by norm_num)).trans_le hr
    have hD := bounded_darboux_derivative φ Lφ hφ hL N hN hForcing r hp
    change ‖Function.update W 0 Λ r‖ ≤ _
    rw [Function.update_of_ne hp.ne']
    calc
      _ ≤ ‖S r * deriv G r‖ * ‖φ r‖ + ‖P r‖ * ‖deriv φ r‖ := by
        have hRearrange : G r * (S r * deriv φ r) = P r * deriv φ r := by dsimp only [P]; ring
        rw [show W r = (S r * deriv G r) * φ r - G r * (S r * deriv φ r) by rfl,hRearrange]
        simpa only [norm_mul] using norm_sub_le ((S r * deriv G r) * φ r) (P r * deriv φ r)
      _ ≤ (C * Real.exp ((1 - s) * r)) * M + (C * Real.exp ((1 - s) * r)) * N :=
        add_le_add (mul_le_mul (hB r hr).2 (hM r hp.le) (norm_nonneg _) (by positivity))
          (mul_le_mul (hB r hr).1 hD (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hJ : ContinuousOn J (Ioi 0) :=
    (hL.add (continuousOn_const.mul hφ.continuous.continuousOn)).mono Ioi_subset_Ici_self
  have hInt : IntegrableOn (fun r => P r * J r) (Ioi 0) := by
    apply (free_hyperbolic_green_density_integrable s hs).mul_bdd
      (hJ.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖Lφ r + c * φ r‖ ≤ N + ‖c‖ * M
    refine (norm_add_le _ _).trans (add_le_add (hN r (mem_Ioi.mp hr).le) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM r (mem_Ioi.mp hr).le) (norm_nonneg _)
  change (∫ r in Ioi (0 : ℝ), P r * J r) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hC₀ hDeriv₀ hInt hInf]
  change 0 - Function.update W 0 Λ 0 = _
  simp only [Function.update_self,zero_sub,Λ,neg_mul,neg_neg]

end WP.V5.Spectral.SchulzeExact
