import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrability of the free Green profile and decay of its
physical hyperbolic flux at infinity. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The radial derivative has one extra power of decay in the
physical variable (2(\cosh r-1)). -/
theorem free_hyperbolic_resolvent_kernel_derivative_power_bound (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      ‖deriv (freeHyperbolicResolventKernel (s : ℂ)) t‖ ≤ C * t ^ (-s - 1) := by
  let β (x : ℝ) := (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((s : ℂ) - 1)
  let A := ∫ x in Ioo (0 : ℝ) 1, ‖β x‖
  let P := ‖(4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)‖ * ‖-(s : ℂ)‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsRe : 0 < ((s : ℝ) : ℂ).re := hs
  have hβ : IntegrableOn β (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mp
      (Complex.betaIntegral_convergent hsRe hsRe)
  refine ⟨P * A, mul_nonneg hP hA,?_⟩
  intro t ht
  let J := ∫ x in Ioo (0 : ℝ) 1, β x * ((4 * x + t : ℝ) : ℂ) ^ (-(s : ℂ) - 1)
  have hBound : ‖J‖ ≤ A * t ^ (-s - 1) := by
    change ‖∫ x in Ioo (0 : ℝ) 1, β x * ((4 * x + t : ℝ) : ℂ) ^ (-(s : ℂ) - 1)‖ ≤ _
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hβ.norm.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hPos : 0 < 4 * x + t := by linarith [hx.1]
    change ‖β x * ((4 * x + t : ℝ) : ℂ) ^ (-(s : ℂ) - 1)‖ ≤ _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hPos]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht (by linarith [hx.1]) (by linarith)) (norm_nonneg _)
  have hD : deriv (freeHyperbolicResolventKernel (s : ℂ)) t =
      ((4 : ℂ) ^ ((s : ℂ) - 1) / (Real.pi : ℂ)) * (-(s : ℂ) * J) :=
    (free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hsRe t ht).1.deriv
  rw [hD,norm_mul,norm_mul]
  calc
    _ = P * ‖J‖ := by
      dsimp only [P]
      ring
    _ ≤ P * (A * t ^ (-s - 1)) := mul_le_mul_of_nonneg_left hBound hP
    _ = _ := by ring

/-- The derivative of the Green profile in the physical radial coordinate. -/
theorem free_hyperbolic_green_profile_hasDerivAt (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (freeHyperbolicGreenProfile (s : ℂ))
      (((2 * Real.sinh r : ℝ) : ℂ) *
        deriv (freeHyperbolicResolventKernel (s : ℂ)) (2 * (Real.cosh r - 1))) r := by
  let σ (q : ℝ) := 2 * (Real.cosh q - 1)
  have hσ : HasDerivAt σ (2 * Real.sinh r) r :=
    ((Real.hasDerivAt_cosh r).sub_const 1).const_mul 2
  have hPos : 0 < σ r :=
    mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))
  have hK := (free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hs (σ r) hPos).1
  have hD := hK.scomp r hσ
  rw [← hK.deriv] at hD
  change HasDerivAt (fun q => freeHyperbolicResolventKernel (s : ℂ) (σ q)) _ r
  simpa only [Function.comp_def,Complex.real_smul] using hD

private theorem sigma_exp_floor (r : ℝ) (hr : Real.log 4 ≤ r) :
    Real.exp r / 2 ≤ 2 * (Real.cosh r - 1) := by
  have h4 := Real.exp_le_exp.mpr hr
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h4
  rw [Real.cosh_eq]
  nlinarith only [h4, Real.exp_pos (-r)]

private theorem sinh_le_exp (r : ℝ) : Real.sinh r ≤ Real.exp r := by
  rw [Real.sinh_eq]
  linarith only [Real.exp_pos r,Real.exp_pos (-r)]

private theorem radial_power_tail (s r : ℝ) (hs : 0 < s) (hr : Real.log 4 ≤ r) :
    Real.sinh r * (2 * (Real.cosh r - 1)) ^ (-s) ≤
      ((2 : ℝ) ^ (-s))⁻¹ * Real.exp ((1 - s) * r) := by
  have hF := sigma_exp_floor r hr
  have he : 0 < Real.exp r / 2 := by positivity
  have ht := he.trans_le hF
  have hB := Real.rpow_le_rpow_of_nonpos he hF (neg_nonpos.mpr hs.le)
  calc
    _ ≤ Real.exp r * ((Real.exp r / 2) ^ (-s)) :=
      mul_le_mul (sinh_le_exp r) hB (Real.rpow_nonneg ht.le _) (Real.exp_pos r).le
    _ = ((2 : ℝ) ^ (-s))⁻¹ * (Real.exp r * Real.exp (r * -s)) := by
      rw [Real.div_rpow (Real.exp_pos r).le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (Real.exp_pos r), Real.log_exp,div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Exponential decay of the Green row and its flux after multiplication
by the actual hyperbolic volume density. -/
theorem free_hyperbolic_green_density_and_flux_tail (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ Real.log 4,
      ‖(Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r‖ ≤
        C * Real.exp ((1 - s) * r) ∧
      ‖(Real.sinh r : ℂ) * deriv (freeHyperbolicGreenProfile (s : ℂ)) r‖ ≤
        C * Real.exp ((1 - s) * r) := by
  have hsPos : 0 < s := zero_lt_one.trans hs
  obtain ⟨A,hA,hK⟩ := free_hyperbolic_resolvent_kernel_power_bound s s 1 hsPos zero_lt_one
  obtain ⟨B,hB,hKD⟩ := free_hyperbolic_resolvent_kernel_derivative_power_bound s hsPos
  let Q := ((2 : ℝ) ^ (-s))⁻¹
  have hQ : 0 ≤ Q := by positivity
  refine ⟨(A + 4 * B) * Q, by positivity,?_⟩
  intro r hr
  let t := 2 * (Real.cosh r - 1)
  have hT : Real.exp r / 2 ≤ t := sigma_exp_floor r hr
  have hExp : 4 ≤ Real.exp r := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr hr
  have ht₁ : 1 ≤ t := by linarith
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  have hr₀ : 0 < r := (Real.log_pos (by norm_num)).trans_le hr
  have hSinh : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hr₀.le
  have hBase := radial_power_tail s r hsPos hr
  have hK0 : ‖freeHyperbolicGreenProfile (s : ℂ) r‖ ≤ A * t ^ (-s) := hK (s : ℂ) t (by simp) (by simp) ht₁
  have hNormSinh : ‖(Real.sinh r : ℂ)‖ = Real.sinh r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSinh]
  constructor
  · rw [norm_mul,hNormSinh]
    calc
      _ ≤ Real.sinh r * (A * t ^ (-s)) := mul_le_mul_of_nonneg_left hK0 hSinh
      _ = A * (Real.sinh r * t ^ (-s)) := by ring
      _ ≤ A * (Q * Real.exp ((1 - s) * r)) := mul_le_mul_of_nonneg_left hBase hA
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (by linarith) hQ
  · have hDeriv := (free_hyperbolic_green_profile_hasDerivAt s r hsPos hr₀).deriv
    have hNormTwice : ‖((2 * Real.sinh r : ℝ) : ℂ)‖ = 2 * Real.sinh r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hDeriv,norm_mul,norm_mul,hNormSinh,hNormTwice]
    have hPT : t ^ (-s - 1) = t ^ (-s) / t := by
      rw [sub_eq_add_neg,Real.rpow_add ht,Real.rpow_neg_one,div_eq_mul_inv]
    have hS : Real.sinh r / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith [sinh_le_exp r])
    calc
      _ ≤ Real.sinh r * (2 * Real.sinh r * (B * t ^ (-s - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKD t ht) (by positivity)) hSinh
      _ = 2 * B * (Real.sinh r / t) * (Real.sinh r * t ^ (-s)) := by rw [hPT]; ring
      _ ≤ 2 * B * 2 * (Q * Real.exp ((1 - s) * r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hBase (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (by linarith) hQ

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

private theorem greenDensity_continuousOn (s : ℝ) (hs : 1 < s) :
    ContinuousOn (fun r : ℝ => (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r)
      (Ici 0) := by
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let F (r : ℝ) : ℂ := (Real.sinh r : ℂ) * G r
  change ContinuousOn F (Ici 0)
  intro r hr
  rcases hr.out.eq_or_lt with h₀ | hp
  · subst r
    have hZero : F 0 = 0 := by simp [F]
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0))
    rw [hZero]
    exact free_hyperbolic_green_density_zero s hs
  · have hsRe : 0 < ((s : ℝ) : ℂ).re := zero_lt_one.trans hs
    have hPos : 0 < 2 * (Real.cosh r - 1) :=
      mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hp.ne'))
    have hD := (free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hsRe _ hPos).1
    let σ (q : ℝ) := 2 * (Real.cosh q - 1)
    have hσ : ContinuousAt σ r := (((Real.hasDerivAt_cosh r).sub_const 1).const_mul 2).continuousAt
    have hK : ContinuousAt (freeHyperbolicResolventKernel (s : ℂ)) (σ r) := hD.continuousAt
    have hG : ContinuousAt G r := ContinuousAt.comp (f := σ) (x := r) hK hσ
    exact ((Complex.continuous_ofReal.comp Real.continuous_sinh).continuousAt.mul hG).continuousWithinAt

/-- The explicit Green row is absolutely integrable against the real
hyperbolic radial measure, including at its pole. -/
theorem free_hyperbolic_green_density_integrable (s : ℝ) (hs : 1 < s) :
    IntegrableOn (fun r : ℝ => (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r)
      (Ioi 0) := by
  let F (r : ℝ) : ℂ := (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r
  let R := Real.log 4
  have hF := greenDensity_continuousOn s hs
  obtain ⟨C,-,hB⟩ := free_hyperbolic_green_density_and_flux_tail s hs
  have hIcc : IntegrableOn F (Icc 0 R) := (hF.mono Icc_subset_Ici_self).integrableOn_Icc
  have hIoi : IntegrableOn F (Ioi R) := by
    have hMeas : AEStronglyMeasurable F (volume.restrict (Ioi R)) :=
      (hF.mono (fun r hr => (Real.log_nonneg (by norm_num)).trans (mem_Ioi.mp hr).le)
        ).aestronglyMeasurable measurableSet_Ioi
    apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) R).const_mul C).mono' hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hB r (mem_Ioi.mp hr).le).1
  apply (hIcc.union hIoi).mono_set
  intro r hr
  by_cases hr' : r ≤ R
  · exact Or.inl ⟨(mem_Ioi.mp hr).le,hr'⟩
  · exact Or.inr (mem_Ioi.mpr (lt_of_not_ge hr'))

private theorem greenFlux_tendsto_atTop (s : ℝ) (hs : 1 < s) :
    Tendsto (fun r : ℝ => (Real.sinh r : ℂ) * deriv (freeHyperbolicGreenProfile (s : ℂ)) r)
      atTop (𝓝 0) := by
  obtain ⟨C,-,hB⟩ := free_hyperbolic_green_density_and_flux_tail s hs
  have hArg : Tendsto (fun r : ℝ => (1 - s) * r) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hs)
  have hE := Real.tendsto_exp_atBot.comp hArg
  have hLimit : Tendsto (fun r : ℝ => C * Real.exp ((1 - s) * r)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hE.const_mul C
  refine squeeze_zero_norm' ?_ hLimit
  filter_upwards [eventually_ge_atTop (Real.log 4)] with r hr using (hB r hr).2

/-- Integrated against the circumference-normalized radial measure, the
free resolvent has precisely the mass of the inverse positive shift. -/
theorem free_hyperbolic_green_density_integral (s : ℝ) (hs : 1 < s) :
    (∫ r in Ioi (0 : ℝ), (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ / ((s : ℂ) * ((s : ℂ) - 1)) := by
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let d := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let V (r : ℝ) := (Real.sinh r : ℂ) * deriv G r
  let V₀ := Function.update V 0 (-d)
  let F (r : ℝ) := (Real.sinh r : ℂ) * G r
  have hr₀ : 0 < ((s : ℝ) : ℂ).re := zero_lt_one.trans hs
  have hC : ContinuousWithinAt V₀ (Ici (0 : ℝ)) 0 := by
    apply continuousWithinAt_update_same.mpr
    have hSet : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      constructor
      · exact fun hx => lt_of_le_of_ne hx.1 (Ne.symm hx.2)
      · intro hx
        have hPos : 0 < x := mem_Ioi.mp hx
        exact ⟨mem_Ici.mpr hPos.le, by simpa only [mem_singleton_iff] using hPos.ne'⟩
    rw [hSet]
    exact free_hyperbolic_green_profile_flux s hs
  have hD (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt V₀ (F r * c) r := by
    have h := free_hyperbolic_green_profile_divergence (s : ℂ) hr₀ r hr
    have h' : HasDerivAt V (F r * c) r := by
      convert h using 1
      dsimp only [F,c,G]
      ring
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact Function.update_of_ne hx.ne' _ _
  have hAtTop : Tendsto V₀ atTop (𝓝 0) := by
    refine (greenFlux_tendsto_atTop s hs).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change V r = Function.update V 0 (-d) r
    exact (Function.update_of_ne hr.ne' _ _).symm
  have hInt : IntegrableOn (fun r => F r * c) (Ioi 0) :=
    (free_hyperbolic_green_density_integrable s hs).mul_const _
  have hIntegral := integral_Ioi_of_hasDerivAt_of_tendsto hC hD hInt hAtTop
  have hV₀ : V₀ 0 = -d := Function.update_self _ _ _
  rw [integral_mul_const,hV₀,zero_sub,neg_neg] at hIntegral
  have hc : c ≠ 0 := by
    have hs₀ : 0 < s := zero_lt_one.trans hs
    have hs₁ : 0 < s - 1 := sub_pos.mpr hs
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs₀.ne')
      (by rw [← Complex.ofReal_one,← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hs₁.ne')
  exact (eq_div_iff hc).mpr hIntegral

end WP.V5.Spectral.SchulzeExact
