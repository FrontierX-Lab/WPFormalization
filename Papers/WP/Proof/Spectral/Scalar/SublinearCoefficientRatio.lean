import Papers.WP.Proof.Spectral.Scalar.SublinearParentMass
import Papers.WP.Proof.Volumes.PointMassCompactIntegral
import Papers.WP.Proof.Volumes.PointMassFourier
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ActualFactors

/-! The scalar coefficient estimate (S.4) for a positive residual series. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open WP.Analysis WP.PositiveConvolution Set

/-- The fixed positive constant `D` in the lower bound for the universal
exponent can be any absolute constant. The constants in the resulting
coefficient bound are uniform in the genera, cusp counts and residual series. -/
theorem sublinear_coefficient_ratio (D : ℝ) (hD : 0 < D) :
    ∃ K C : ℝ, ∃ n₀ : ℕ, 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (g n b a₀ H : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        1 ≤ b → a₀ ≤ n → 1 ≤ H → (g : ℝ) / (D * (b : ℝ)) ≤ H →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          ∀ R : ℂ → ℂ, AnalyticOnNhd ℂ R (Metric.ball 0 xCritical) →
            (∀ j, 0 ≤ realCoeff R j ∧ (coeff R j).im = 0) →
            0 < (R x).re →
            let G := fun z => universalV P z ^ H * R z
            realCoeff G (n - a₀) / realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
              K * Real.sqrt b * x ^ ((a₀ : ℤ) - 1) * ((G x).re / markedF P g 1 x) := by
  obtain ⟨c, C, n₀, x₀, y, hc, hC, hn₀, hx₀, hxy, hyc, hparent⟩ := sublinear_parent_mass
  by_cases hex : Nonempty PsiTheory
  · obtain ⟨P₀⟩ := hex
    obtain ⟨B, hB, hcompact⟩ := compact_character_integral_scaled_bound P₀ 1 x₀
      zero_lt_one hx₀ (hxy.trans hyc)
    let L : ℝ := (2 * Real.pi)⁻¹ * B
    have hL : 0 < L := by dsimp [L]; positivity
    let K : ℝ := 2 * L * Real.sqrt D / c
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K, C, n₀, hK, hC, hn₀, ?_⟩
    intro P g n b a₀ H hn hgen hb ha₀ hH hexponent x hx hsaddle R hR hRcoeff hRpos
    have hP : P = P₀ := P.eq_of_unique P₀
    subst P₀
    obtain ⟨_, _, hxsmall, hp⟩ := hparent P g n hn hgen x hx hsaddle
    let W : ℝ := (H : ℝ) * euler Psi x
    let G : ℂ → ℂ := fun z => universalV P z ^ H * R z
    let F : ℂ → ℂ := iteratedDeriv 1 (Phi P g)
    let pF : ℝ := realCoeff F (n - 1) * x ^ (n - 1) / (F x).re
    let pG : ℝ := realCoeff G (n - a₀) * x ^ (n - a₀) / (G x).re
    change realCoeff G (n - a₀) / realCoeff F (n - 1) ≤
      K * Real.sqrt b * x ^ ((a₀ : ℤ) - 1) * ((G x).re / (F x).re)
    change c / Real.sqrt n ≤ pF at hp
    have hn₂ : 2 ≤ n := hn₀.trans hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    have hnpos : (0 : ℝ) < n := by linarith
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hν : 0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le, hx.2⟩)
    have hW : 0 < W := mul_pos hHpos hν
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    have hsW : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
    have hRsum (z : ℂ) (hz : ‖z‖ < xCritical) : HasSum (fun j => coeff R j * z ^ j) (R z) :=
      analytic_ball_hasSum R xCritical xCritical_pos_parameter
        (fun w hw => hR w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)) z hz
    have hRim : (R x).im = 0 := by
      have hs := Complex.imCLM.hasSum (hRsum x (by simpa only [Complex.norm_of_nonneg hx.1.le] using hx.2))
      change HasSum (fun j => (coeff R j * (x : ℂ) ^ j).im) (R x).im at hs
      have hterm (j : ℕ) : (coeff R j * (x : ℂ) ^ j).im = 0 := by
        simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, (hRcoeff j).2,
          mul_zero, zero_mul, add_zero]
      exact (hasSum_zero.unique (by simpa only [hterm] using hs)).symm
    have hpoint := point_mass_fourier_reduction P H x hx R hR hRcoeff hRpos hRim hRsum (n - a₀)
    have hcircle := hcompact H H hH hH (by rw [one_mul]) x ⟨hx.1, hxsmall⟩
    have hpG : pG ≤ L / Real.sqrt W := by
      apply (le_div_iff₀ hsW).mpr
      calc
        pG * Real.sqrt W ≤ (2 * Real.pi)⁻¹ *
            ((∫ θ : ℝ in (-Real.pi)..Real.pi,
              ‖universalV P ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / universalV P x‖ ^ H) *
                Real.sqrt W) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpoint hsW.le
        _ ≤ L := mul_le_mul_of_nonneg_left hcircle (by positivity)
    have hgn : (n : ℝ) ≤ g := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC hnpos.le
        _ ≤ g := hgen
    have hEuler := WP.BoundaryConvolution.boundary_variance_ge_mean x hx
    have hnv : (n : ℝ) ≤ 4 * (g : ℝ) * euler Psi x := by
      have h := mul_le_mul_of_nonneg_left hEuler (show 0 ≤ 2 * (g : ℝ) - 1 by linarith)
      linarith [h, hsaddle]
    have hHg := (div_le_iff₀ (mul_pos hD hbpos)).mp hexponent
    have hvariance : (n : ℝ) ≤ 4 * D * (b : ℝ) * W := by
      calc
        (n : ℝ) ≤ 4 * (g : ℝ) * euler Psi x := hnv
        _ ≤ 4 * ((H : ℝ) * (D * (b : ℝ))) * euler Psi x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHg (by norm_num)) hν.le
        _ = 4 * D * (b : ℝ) * W := by dsimp [W]; ring
    have hsqrt : Real.sqrt n ≤ 2 * Real.sqrt D * Real.sqrt b * Real.sqrt W := by
      have h := Real.sqrt_le_sqrt hvariance
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * D * (b : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ 4 * D), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
      norm_num at h
      exact h
    have hmass : pG ≤ (K * Real.sqrt b) * pF := by
      calc
        pG ≤ L / Real.sqrt W := hpG
        _ ≤ (2 * L * Real.sqrt D * Real.sqrt b) / Real.sqrt n := by
          apply (div_le_div_iff₀ hsW hsn).mpr
          calc
            L * Real.sqrt n ≤ L * (2 * Real.sqrt D * Real.sqrt b * Real.sqrt W) :=
              mul_le_mul_of_nonneg_left hsqrt hL.le
            _ = _ := by ring
        _ = (K * Real.sqrt b) * (c / Real.sqrt n) := by
          dsimp [K]
          field_simp [hc.ne', hsn.ne']
        _ ≤ (K * Real.sqrt b) * pF := mul_le_mul_of_nonneg_left hp (by positivity)
    have hFval : 0 < (F x).re := GraphCoefficient.marked_real_positive P g 1 (by decide) x hx
    have hGval : 0 < (G x).re := by
      obtain ⟨hVp, hVi⟩ := universalV_positive_real P x ⟨hx.1.le, hx.2⟩
      have hV : universalV P x = ((universalV P x).re : ℂ) := by
        exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hVi)
      have hR' : R x = ((R x).re : ℂ) := by
        exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hRim)
      change 0 < (universalV P x ^ H * R x).re
      rw [hV, hR', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (pow_pos hVp _) hRpos
    have hpF : 0 < pF := (div_pos hc hsn).trans_le hp
    have hcoeffF : 0 < realCoeff F (n - 1) :=
      pos_of_mul_pos_left ((div_pos_iff_of_pos_right hFval).mp hpF) (pow_nonneg hx.1.le _)
    have hpower : x ^ (n - 1) = x ^ (n - a₀) * x ^ ((a₀ : ℤ) - 1) := by
      rw [← zpow_natCast, ← zpow_natCast _ (n - a₀), ← zpow_add₀ hx.1.ne']
      congr 1
      omega
    have hr : pG / pF ≤ K * Real.sqrt b := by
      apply (div_le_iff₀ hpF).mpr
      exact hmass
    calc
      _ = (pG / pF) * (x ^ ((a₀ : ℤ) - 1) * ((G x).re / (F x).re)) := by
        dsimp only [pF, pG]
        rw [hpower]
        field_simp [hcoeffF.ne', hGval.ne', hFval.ne', hx.1.ne', (zpow_pos hx.1 _).ne']
      _ ≤ (K * Real.sqrt b) * (x ^ ((a₀ : ℤ) - 1) * ((G x).re / (F x).re)) :=
        mul_le_mul_of_nonneg_right hr (mul_pos (zpow_pos hx.1 _) (div_pos hGval hFval)).le
      _ = _ := by ring
  · refine ⟨1, C, n₀, zero_lt_one, hC, hn₀, ?_⟩
    intro P
    exact (hex ⟨P⟩).elim

end WP.V5.Stage1.CriticalMovingNumerics
