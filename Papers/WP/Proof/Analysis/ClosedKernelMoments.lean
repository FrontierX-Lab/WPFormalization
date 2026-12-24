import Papers.WP.Proof.Marked.SignedDilatonMoments
import Papers.WP.Proof.Marked.DilatonRefinement
import Papers.WP.Proof.Analysis.CriticalKernelLipschitz

/-! Uniform real absolute moments and the complex signed identities at the physical endpoint. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP

/-- Both assertions in (6.5), with an arbitrary real moment order. -/
theorem dilaton_real_absolute_moments (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0 : ℝ) y₀,
      HasSum (canonicalDilatonCoefficient Y) (A Y) ∧
      Summable (fun d : ℕ => (1+(d:ℝ))^k * |canonicalDilatonCoefficient Y d|) ∧
      (∑' d : ℕ, (1+(d:ℝ))^k * |canonicalDilatonCoefficient Y d|) ≤ C := by
  obtain ⟨q,hq⟩ := exists_nat_ge k
  obtain ⟨C,hC,h⟩ := canonicalDilatonCoefficient_moment_tsum_uniform q
  refine ⟨C,hC,?_⟩
  intro Y hY
  have hs := canonicalDilatonCoefficient_moment_summable q Y hY
  have hle (d : ℕ) : (1+(d:ℝ))^k * |canonicalDilatonCoefficient Y d| ≤
      ((d:ℝ)+1)^q * |canonicalDilatonCoefficient Y d| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [add_comm, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hq
  have ht : Summable (fun d : ℕ => (1+(d:ℝ))^k * |canonicalDilatonCoefficient Y d|) :=
    Summable.of_nonneg_of_le
      (fun d => mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)) hle hs
  exact ⟨canonicalDilatonCoefficient_hasSum Y, ht, (ht.tsum_le_tsum hle hs).trans (h Y hY)⟩

namespace Analysis

lemma closed_barH_second_real (Y : ℝ) : (deriv (deriv (barH Y)) 1).im = 0 := by
  simpa only [Complex.ofReal_one] using entire_ofReal_im_zero_of_realCoefficients
    (deriv (deriv (barH Y))) ((barH_differentiable Y).deriv.deriv)
    (realCoefficients_deriv (realCoefficients_deriv (barH_realCoefficients Y))) 1

lemma closed_barK_second_real (Y : ℝ) : (iteratedDeriv 2 (barK Y) 1).im = 0 := by
  rw [show (2 : ℕ) = Nat.succ (Nat.succ 0) from rfl, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero]
  simpa only [Complex.ofReal_one] using entire_ofReal_im_zero_of_realCoefficients
    (deriv (deriv (barK Y))) ((barK_differentiable Y).deriv.deriv)
    (realCoefficients_deriv (realCoefficients_deriv (barK_realCoefficients Y))) 1

end Analysis

/-- The three signed moments, with the full second derivative of the analytic kernel. -/
theorem signed_dilaton_moments_closed (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    (∑' d : ℕ, canonicalDilatonCoefficient Y d) = A Y ∧
    (∑' d : ℕ, (d:ℝ) * canonicalDilatonCoefficient Y d) = -A Y/2 ∧
    ((∑' d : ℕ, (d:ℝ)^2 * canonicalDilatonCoefficient Y d : ℝ) : ℂ) =
      deriv (deriv (barH Y)) 1 / 3 - 7 * (A Y : ℂ) / 2 := by
  refine ⟨(canonicalDilatonCoefficient_hasSum Y).tsum_eq,
    (canonicalDilatonCoefficient_first_hasSum Y hY).tsum_eq, ?_⟩
  rw [(canonicalDilatonCoefficient_second_hasSum Y hY).tsum_eq]
  have hr : ((deriv (deriv (barH Y)) 1).re : ℂ) = deriv (deriv (barH Y)) 1 := by
    apply Complex.ext <;> simp [Analysis.closed_barH_second_real]
  push_cast
  rw [hr]

/-- Equation (7.1) with a single uniform bound, including the removable endpoint. -/
theorem kernel_action_moments_closed :
    ∃ B : ℝ, 0 < B ∧ ∀ Y ∈ Icc (0 : ℝ) y₀,
      (Theta Y : ℂ) = -1 / deriv (barK Y) 1 ∧
      (moment₁ Y : ℂ) = iteratedDeriv 2 (barK Y) 1 / (2 * (deriv (barK Y) 1)^2) ∧
      Z Y = Real.sqrt 2 * action Y ∧ |Theta Y| ≤ B ∧ |moment₁ Y| ≤ B := by
  obtain ⟨B,hB,h⟩ := dilaton_weight_moments_abs_uniform
  refine ⟨B,hB,?_⟩
  intro Y hY
  have h1 : ((deriv (barK Y) 1).re : ℂ) = deriv (barK Y) 1 := by
    apply Complex.ext <;> simp [Analysis.barK_deriv_one_real]
  have h2 : ((iteratedDeriv 2 (barK Y) 1).re : ℂ) = iteratedDeriv 2 (barK Y) 1 := by
    apply Complex.ext <;> simp [Analysis.closed_barK_second_real]
  refine ⟨?_,?_,?_,h Y hY⟩
  · rw [Theta, Analysis.theta_sum_kernel_deriv Y hY]
    push_cast
    rw [h1]
  · rw [moment₁, Analysis.first_weight_moment_kernel_deriv Y hY]
    push_cast
    rw [h1,h2]
  · rcases hY.2.eq_or_lt with he|hl
    · subst Y
      simp [Z, a_y₀_zero, action, T]
    · exact (kernel_action_moments Y ⟨hY.1,hl⟩).2.2

/-- The uniform estimate (7.15) on the full matching window for every coefficient. -/
theorem critical_theta_closed_window :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ h ≥ N, ∀ Y ∈ Icc (0:ℝ) y₀,
      y₀-Y ≤ 1/(h:ℝ)^2 → ∀ l : ℕ, 1 ≤ theta Y l ∧
        theta Y l ≤ 1 + C*(y₀-Y) ∧ theta Y l ≤ 1 + C/(h:ℝ)^2 := by
  obtain ⟨C,δ,hC,hδ,hθ⟩ := Analysis.theta_critical_lipschitz
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  refine ⟨C,hC,n+1,?_⟩
  intro h hh Y hY hw l
  have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hhp : (0:ℝ) < h := lt_of_lt_of_le zero_lt_one hh₁
  have he : 1/δ ≤ (h:ℝ)^2 := by
    refine hn.le.trans ?_
    have hnh : (n:ℝ) ≤ h := by exact_mod_cast (show n ≤ h by omega)
    nlinarith
  have hwδ : y₀-Y ≤ δ := hw.trans ((div_le_iff₀ (by positivity : 0 < (h:ℝ)^2)).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ hδ).mp he))
  obtain ⟨lo,hi⟩ := hθ Y hY hwδ l
  refine ⟨lo,hi,hi.trans ?_⟩
  calc
    _ ≤ 1 + C*(1/(h:ℝ)^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hC.le)
    _ = _ := by ring

end WP
