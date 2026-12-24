import Papers.WP.Proof.HigherOrder.V5NoncriticalBackgroundIdentity

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.Analysis

lemma regularized_kernel_coeff_noncritical (B : ℂ → ℂ → ℂ) (R : ℂ → ℂ)
    (hB0 : ∀ z, B z 0 = deriv X z) (hR0 : R (y₀:ℂ) = 0)
    (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0) (hunit : complexAUnit (Y:ℂ) ≠ 0)
    (hr : R (Y:ℂ) = (r Y:ℂ)) (n : ℕ) :
    regularizedKernelCoeff B R n (Y:ℂ) = WP.coeff (fun w => B (Y:ℂ) ((r Y:ℂ)*w)/(a Y:ℂ)) n := by
  by_cases hn : n=0
  · subst n
    have haC : (a Y:ℂ) ≠ 0 := by exact_mod_cast ha
    simp only [regularizedKernelCoeff,ite_true,WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,
      Nat.cast_one,div_one,mul_zero,hB0,derivX_ofReal,div_self haC]
  · rw [regularizedKernelCoeff_scale B R n (by omega) hR0 (Y:ℂ)
      (by exact_mod_cast hy) hunit,coeff_scaled_div,hr,derivX_ofReal]

lemma regularized_kernel_value_noncritical (B : ℂ → ℂ → ℂ) (R : ℂ → ℂ)
    (hB0 : ∀ z, B z 0 = deriv X z) (hR0 : R (y₀:ℂ) = 0)
    (Y : ℝ) (ha : a Y ≠ 0) (hunit : complexAUnit (Y:ℂ) ≠ 0)
    (hr : R (Y:ℂ) = (r Y:ℂ)) (w : ℂ) :
    regularizedKernel B R (Y:ℂ) w = B (Y:ℂ) ((r Y:ℂ)*w)/(a Y:ℂ) := by
  let N : ℂ → ℂ := fun z => B z (R z*w)
  have hN0 : N (y₀:ℂ) = 0 := by dsimp [N];rw [hR0,zero_mul,hB0,derivX_y₀_zero]
  have hN := sub_smul_dslope N (y₀:ℂ) (Y:ℂ)
  simp only [smul_eq_mul,hN0,sub_zero] at hN
  have hA := complexAUnit_factor (Y:ℂ)
  rw [derivX_ofReal] at hA
  have haC : (a Y:ℂ) ≠ 0 := by exact_mod_cast ha
  change dslope N (y₀:ℂ) (Y:ℂ)/complexAUnit (Y:ℂ) = B (Y:ℂ) ((r Y:ℂ)*w)/(a Y:ℂ)
  apply (div_eq_div_iff hunit haC).mpr
  rw [←hA]
  calc
    _ = (((Y:ℂ)-(y₀:ℂ))*dslope N (y₀:ℂ) (Y:ℂ))*complexAUnit (Y:ℂ) := by ring
    _ = N (Y:ℂ)*complexAUnit (Y:ℂ) := by rw [hN]
    _ = _ := by dsimp [N];rw [hr]

lemma actual_kernel_inputs_restrict_noncritical (P : PsiTheory) (R : ℂ → ℂ)
    (hR0 : R (y₀:ℂ) = 0) (Y : ℝ) (hy : Y ≠ y₀) (ha : a Y ≠ 0)
    (hunit : complexAUnit (Y:ℂ) ≠ 0) (hr : R (Y:ℂ) = (r Y:ℂ)) :
    ComplexCanonical.kernelA R (Y:ℂ) = (A Y:ℂ) ∧
    (∀ l, complexWeightCoeff R l (Y:ℂ) = (weight Y l:ℂ)) ∧
    (∀ d, ComplexCanonical.bCoeff R (Y:ℂ) d = (WP.HigherOrder.bCoeff Y d:ℂ)) ∧
    (∀ g d, ComplexCanonical.smallW P R (Y:ℂ) g d = (WP.HigherOrder.smallW P Y g d:ℂ)) := by
  have hK : ∀ n, regularizedKernelCoeff K R n (Y:ℂ) = WP.coeff (barK Y) n := by
    intro n
    rw [regularized_kernel_coeff_noncritical K R K_zero hR0 Y hy ha hunit hr n]
    congr 1
    funext w
    simp only [barK,ite_eq_right hy]
  have hH : ∀ n, regularizedKernelCoeff H R n (Y:ℂ) = WP.coeff (barH Y) n := by
    intro n
    rw [regularized_kernel_coeff_noncritical H R H_zero hR0 Y hy ha hunit hr n]
    congr 1
    funext w
    simp only [barH,ite_eq_right hy]
  have hθ : ∀ n, complexThetaCoeff R n (Y:ℂ) = (theta Y n:ℂ) := by
    intro n
    have he : complexKernelSeries R (Y:ℂ) = taylor (barK Y) := by
      ext m
      simp only [complexKernelSeries,PowerSeries.coeff_mk,taylor_coeff]
      exact hK m
    have hb : AnalyticAt ℂ (barK Y) 0 := (barK_differentiable Y).analyticAt 0
    have h0 : barK Y 0 ≠ 0 := by
      have haC : (a Y:ℂ) ≠ 0 := by exact_mod_cast ha
      simp only [barK,ite_eq_right hy,mul_zero,K_zero,derivX_ofReal,div_self haC,ne_eq]
      exact one_ne_zero
    rw [complexThetaCoeff,he,←taylor_inv hb h0,taylor_coeff]
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using realCoefficients_inv hb h0 (barK_realCoefficients Y) n
  refine ⟨?_,?_,?_,?_⟩
  · unfold ComplexCanonical.kernelA
    rw [regularized_kernel_value_noncritical H R H_zero hR0 Y ha hunit hr 1]
    have hh : H (Y:ℂ) ((r Y:ℂ)*1)/(a Y:ℂ) = barH Y 1 := by simp only [barH,ite_eq_right hy]
    rw [hh]
    have hre : barH Y 1 = ((barH Y 1).re:ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using barH_one_im_zero Y
    rw [hre]
    simp only [A,Complex.ofReal_div,Complex.ofReal_ofNat]
  · intro l
    unfold complexWeightCoeff
    rw [hθ l]
    by_cases hl : l=0
    · simp only [ite_eq_left hl,weight,Complex.ofReal_sub,Complex.ofReal_zero]
    · rw [ite_eq_right hl,hθ (l-1)]
      simp only [weight,ite_eq_right hl,Complex.ofReal_sub]
  · intro d
    unfold ComplexCanonical.bCoeff complexDilatonCoefficient
    by_cases hd : 1 ≤ d
    · rw [ite_eq_left hd,hH (d-1)]
      have hre : WP.coeff (barH Y) (d-1) = (realCoeff (barH Y) (d-1):ℂ) := by
        apply Complex.ext
        · rfl
        · simpa only [Complex.ofReal_im] using barH_realCoefficients Y (d-1)
      rw [hre]
      simp only [WP.HigherOrder.bCoeff,show d≠0 by omega,ite_false,Complex.ofReal_div,Complex.ofReal_ofNat]
    · have hd0 : d=0 := by omega
      subst d
      simp [WP.HigherOrder.bCoeff]
  · intro g d
    unfold ComplexCanonical.smallW WP.Analysis.complexSmallW WP.HigherOrder.smallW
    rw [complexNormalized_restrict_noncritical P R Y hy ha hK g d]
    push_cast
    rfl

end WP.HigherOrder.V5
