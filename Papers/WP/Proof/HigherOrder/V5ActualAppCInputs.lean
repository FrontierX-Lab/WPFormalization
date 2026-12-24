import Papers.WP.Proof.Statements.V5.HigherOrder.ConsequenceStatements
import Papers.WP.Proof.External.PainleveGIKM
import Papers.WP.Proof.External.PainleveAnalyticData
import Papers.WP.Proof.HigherOrder.PainleveInstantonScaling
import Papers.WP.Proof.External.GammaLaplace
import Papers.WP.Proof.Analysis.WatsonExpansion

/-! The actual Painlevé family, a common jump and contour threshold,
and the Laplace estimate for an arbitrary positive real shift in Appendix C. -/

noncomputable section
set_option autoImplicit false

namespace WP.HigherOrder.V5

open Set MeasureTheory WP.Analysis
open WP.Analysis.PainleveConditionalGIKM WP.Analysis.PainleveKapaevSaddleActual

/-- The original actual family with the numerical Stokes value proved on that family. -/
def actualAppCPainleve : External.PainleveAnalytic.GIKMData :=
  conditionalActualGIKMData
    (actual_numerical_stokes_iff.mpr actual_original_numerical_stokes)

/-- The numerical coefficients and the all-order jump estimate on the same family. -/
theorem actual_painleve_jump_gevrey :
    (∀ j : ℕ, External.painleveAction ^ j * actualAppCPainleve.b j =
      (jumpCoefficient j : ℝ)) ∧
    jumpCoefficient 0 = 1 ∧ jumpCoefficient 1 = -1/8 ∧
    ∃ C B R : ℝ, 0 < C ∧ 0 < B ∧ 0 < R ∧ ∀ L : ℕ, ∀ ξ : ℝ, R ≤ ξ →
      ‖normalizedPainleveJump actualAppCPainleve ξ -
        ∑ j ∈ Finset.range L, ((jumpCoefficient j : ℝ) : ℂ) / (ξ : ℂ)^j‖ ≤
          C * B^L * (L.factorial : ℝ) / ξ^L :=
  ⟨instantonCoefficient_rescaling actualAppCPainleve, jumpCoefficient_zero, jumpCoefficient_one,
    normalizedPainleveJump_gevrey actualAppCPainleve PainleveCCHActual.actualCCHData⟩

set_option maxHeartbeats 1000000 in
-- Keep the precise inner-circle factor while applying the complex contour identity.
/-- The exact coefficient contour above the jump threshold and both uniform expansions. -/
theorem actual_painleve_coefficient_gevrey :
    (∃ ρ C B M : ℝ, actualAppCPainleve.contour_radius ≤ ρ ∧
      0 < C ∧ 0 < B ∧ 0 < M ∧
      let ξ₀ := External.painleveAction * ρ^(5/2 : ℝ)
      0 < ξ₀ ∧
      (∀ L : ℕ, ∀ ξ : ℝ, ξ₀ ≤ ξ →
        ‖normalizedPainleveJump actualAppCPainleve ξ -
          ∑ j ∈ Finset.range L, ((jumpCoefficient j : ℝ) : ℂ) / (ξ : ℂ)^j‖ ≤
            C * B^L * (L.factorial : ℝ) / ξ^L) ∧
      ∀ g : ℕ, 2 ≤ g →
        let ν := 2*(g:ℝ)-1/2
        let f := fun ξ : ℝ => ((Real.exp (-ξ)*ξ^(ν-1) : ℝ) : ℂ) *
          normalizedPainleveJump actualAppCPainleve ξ
        IntegrableOn f (Ioi ξ₀) ∧
        ‖(External.normalizedZeroInstanton g : ℂ) -
          (∫ ξ in Ioi ξ₀, f ξ) / (Real.Gamma ν : ℂ)‖ ≤
          M * (External.painleveAction^2 * ρ^5)^g / Real.Gamma ν) ∧
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g → (K:ℝ) ≤ c*(g:ℝ) →
      |External.normalizedZeroInstanton g -
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j:ℝ) *
          Real.Gamma (2*(g:ℝ)-1/2-(j:ℝ)) / Real.Gamma (2*(g:ℝ)-1/2)| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) ∧
      |External.normalizedZeroInstanton g -
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j
          (complexityShift 1 (PowerSeries.rescale (1/2:ℝ) endpointZ))/(g:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(g:ℝ)^(K+1) := by
  let G := actualAppCPainleve
  refine ⟨?_, (WP.V5.Task2.HigherOrder.painleve_coefficient_complete G).2⟩
  obtain ⟨C, B, R, hC, hB, hR, hj⟩ := actual_painleve_jump_gevrey.2.2.2
  obtain ⟨ρ, hρ, hξ⟩ := painleve_contour_radius_above G R
  obtain ⟨M, hM, hcontour⟩ := G.actual_coefficient_contour ρ hρ
  have hρp := G.contour_radius_pos.trans_le hρ
  have hS := painleveStokes_positive
  have hA := painleveAction_positive
  refine ⟨ρ, C, B, Real.pi / External.stokesAmplitude * M / Real.sqrt External.painleveAction,
    hρ, hC, hB, by positivity, hR.trans_le hξ, fun L ξ h => hj L ξ (hξ.trans h), ?_⟩
  intro g hg
  dsimp only
  have hg₁ : 1 ≤ g := by omega
  obtain ⟨hi, he⟩ := hcontour g hg₁
  rw [integral_Ici_eq_integral_Ioi] at he
  refine ⟨painleve_mellin_integrable G g hg₁ ρ hρp.le
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hi), ?_⟩
  have hgR : 1 ≤ (g:ℝ) := by exact_mod_cast hg₁
  have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < 2*(g:ℝ)-1/2)
  rw [painleve_normalized_contour_error_identity actualAppCPainleve g hg₁ ρ hρp.le,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_neg,
    abs_of_pos Real.pi_pos, abs_of_pos hS, abs_of_pos (Real.rpow_pos_of_pos hA _),
    abs_of_pos hΓ]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [← Real.rpow_eq_pow, painleveAction_gamma_power, painleveAction_squared, mul_pow, pow_mul]
  ring

private lemma appC_moment (h : ℝ) (hh : 0 < h) (j : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-h*t) * t^j) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), Real.exp (-h*t) * t^j) = (j.factorial : ℝ)/h^(j+1) := by
  have hp : 1+(j:ℝ) = ((j+1:ℕ):ℝ) := by push_cast; ring
  have hΓ : Real.Gamma (1+(j:ℝ)) = (j.factorial:ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  constructor
  · simpa only [neg_mul, sub_self, Real.rpow_zero, mul_one] using
      laplace_monomial_integrable 1 h (by norm_num) hh j
  · have H := laplace_monomial_integral 1 h (by norm_num) hh j
    rw [hΓ, hp, Real.rpow_natCast] at H
    simp only [sub_self, Real.rpow_zero, mul_one] at H
    simp only [neg_mul]
    simpa only [one_div,
      inv_pow, div_eq_mul_inv, mul_comm, one_mul, mul_one] using H

set_option maxHeartbeats 900000 in
-- Evaluate all real Taylor monomials and control the integral of the common remainder.
/-- The positive-real shift, removable kernel and integrated bound with L = N + 1. -/
theorem actual_gamma_shift_integral (a : ℝ) (ha : 0 < a) :
    AnalyticAt ℂ (gammaRatioKernel a) 0 ∧
    (∀ t : ℝ, 0 < t →
      gammaRatioKernel a (t:ℂ) = (External.gammaLogRatioKernel a t : ℂ)) ∧
    (∀ h : ℝ, 0 < h →
      IntegrableOn (fun t : ℝ => Real.exp (-h*t) * External.gammaLogRatioKernel a t) (Ioi 0) ∧
      Real.log (Real.Gamma (h+a) / (Real.Gamma h * h^a)) =
        ∫ t in Ioi (0:ℝ), Real.exp (-h*t) * External.gammaLogRatioKernel a t) ∧
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ N : ℕ,
      let c := WP.realCoeff (gammaRatioKernel a)
      (∀ t : ℝ, 0 < t →
        |External.gammaLogRatioKernel a t - ∑ j ∈ Finset.range N, c j * t^j| ≤
          C * B^(N+1) * t^N) ∧
      ∀ h : ℝ, 0 < h →
        |Real.log (Real.Gamma (h+a) / (Real.Gamma h * h^a)) -
          ∑ j ∈ Finset.range N, c j * (j.factorial:ℝ) / h^(j+1)| ≤
          C * B^(N+1) * (N.factorial:ℝ) / h^(N+1) := by
  have H (h : ℝ) (hh : 0 < h) :
      IntegrableOn (fun t : ℝ => Real.exp (-h*t) * External.gammaLogRatioKernel a t) (Ioi 0) ∧
      Real.log (Real.Gamma (h+a) / (Real.Gamma h * h^a)) =
        ∫ t in Ioi (0:ℝ), Real.exp (-h*t) * External.gammaLogRatioKernel a t := by
    have hg := Real.Gamma_pos_of_pos hh
    have hp := Real.rpow_pos_of_pos hh a
    rw [Real.log_div (Real.Gamma_pos_of_pos (add_pos hh ha)).ne'
      (mul_pos hg hp).ne', Real.log_mul hg.ne' hp.ne', Real.log_rpow hh, ← sub_sub]
    exact External.log_gamma_ratio_laplace h a hh ha
  obtain ⟨C, B, hC, hB, hbound⟩ := gammaLogRatioKernel_global_taylor_bound a ha
  refine ⟨gammaRatioKernel_analytic_zero a, fun t ht => gammaRatioKernel_real a t ha ht,
    H, C, max 1 B, hC, by positivity, ?_⟩
  intro N
  let c := WP.realCoeff (gammaRatioKernel a)
  let P (t : ℝ) := ∑ j ∈ Finset.range N, c j * t^j
  let M := C * (max 1 B)^(N+1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hb (t : ℝ) (ht : 0 < t) : |External.gammaLogRatioKernel a t - P t| ≤ M * t^N := by
    have hpow : B^N ≤ (max 1 B)^(N+1) :=
      (pow_le_pow_left₀ hB.le (le_max_right _ _) N).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ N))
    exact (hbound N t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity))
  refine ⟨hb, ?_⟩
  intro h hh
  let f (j : ℕ) (t : ℝ) := c j * (Real.exp (-h*t) * t^j)
  have hi (j : ℕ) (_ : j ∈ Finset.range N) : IntegrableOn (f j) (Ioi 0) :=
    (appC_moment h hh j).1.const_mul (c j)
  have hp (t : ℝ) : Real.exp (-h*t) * P t = ∑ j ∈ Finset.range N, f j t := by
    unfold P f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)
  have he : (∫ t in Ioi (0:ℝ), ∑ j ∈ Finset.range N, f j t) =
      ∑ j ∈ Finset.range N, c j * (j.factorial:ℝ) / h^(j+1) := by
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold f
    rw [integral_const_mul, (appC_moment h hh j).2, ← mul_div_assoc]
  rw [(H h hh).2, ← he, ← integral_sub (H h hh).1 (integrable_finsetSum _ hi)]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_ae (((H h hh).1.sub (integrable_finsetSum _ hi)).abs)
    ((appC_moment h hh N).1.const_mul M) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Pi.sub_apply, ← hp, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le).trans_eq
      (mul_left_comm _ _ _)
  · rw [integral_const_mul, (appC_moment h hh N).2, ← mul_div_assoc]

end WP.HigherOrder.V5
