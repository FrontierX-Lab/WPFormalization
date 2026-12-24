import Papers.WP.Proof.Spectral.Scalar.SublinearCoefficientRatio
import Papers.WP.Proof.Analysis.Taylor

/-! Equation (S.4) for arbitrary nonnegative residual coefficients and all indices. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open WP.Analysis WP.PositiveConvolution Set

private theorem universal_power_pos (P : PsiTheory) (H : ℕ)
    (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (universalV P x ^ H).re ∧ (universalV P x ^ H).re = ‖universalV P x‖ ^ H := by
  obtain ⟨hVp, hVi⟩ := universalV_positive_real P x ⟨hx.1.le, hx.2⟩
  have hV : universalV P x = ((universalV P x).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hVi)
  rw [hV, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hVp]
  exact ⟨pow_pos hVp _, rfl⟩

set_option maxHeartbeats 1000000 in
-- Combine the Fourier mass estimate with the saddle bound uniformly in the index.
private theorem universal_power_ratio (D : ℝ) (hD : 0 < D) :
    ∃ K C : ℝ, ∃ n₀ : ℕ, 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (g n b H : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        1 ≤ b → 1 ≤ H → (g : ℝ) / (D * (b : ℝ)) ≤ H →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          ∀ j : ℕ, realCoeff (fun z => universalV P z ^ H) j /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
            K * Real.sqrt b * x ^ ((n : ℤ) - 1 - j) *
              ((universalV P x ^ H).re / markedF P g 1 x) := by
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
    intro P g n b H hn hgen hb hH hexponent x hx hsaddle j
    have hP : P = P₀ := P.eq_of_unique P₀
    subst P₀
    obtain ⟨_, _, hxsmall, hp⟩ := hparent P g n hn hgen x hx hsaddle
    let W : ℝ := (H : ℝ) * euler Psi x
    let G : ℂ → ℂ := fun z => universalV P z ^ H
    let F : ℂ → ℂ := iteratedDeriv 1 (Phi P g)
    let pF : ℝ := realCoeff F (n - 1) * x ^ (n - 1) / (F x).re
    let pG : ℝ := realCoeff G j * x ^ j / (G x).re
    change realCoeff G j / realCoeff F (n - 1) ≤
      K * Real.sqrt b * x ^ ((n : ℤ) - 1 - j) * ((G x).re / (F x).re)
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
    obtain ⟨hGval, hGnorm⟩ := universal_power_pos P H x hx
    change 0 < (G x).re at hGval
    have hpoint : pG ≤ (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (-Real.pi)..Real.pi,
        ‖universalV P ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / universalV P x‖ ^ H := by
      have h := realCoeff_normalized_circle_bound G xCritical x hx.1 hx.2
        ((universalV_analytic_disk P).pow H) hGval j
      change pG ≤ _ at h
      have hnorm : (G x).re = ‖universalV P x‖ ^ H := hGnorm
      rw [hnorm] at h
      simpa only [G, norm_div, div_pow, norm_pow] using h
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
    have hpF : 0 < pF := (div_pos hc hsn).trans_le hp
    have hcoeffF : 0 < realCoeff F (n - 1) :=
      pos_of_mul_pos_left ((div_pos_iff_of_pos_right hFval).mp hpF) (pow_nonneg hx.1.le _)
    have hpower : x ^ (n - 1) = x ^ j * x ^ ((n : ℤ) - 1 - j) := by
      rw [← zpow_natCast, ← zpow_natCast _ j, ← zpow_add₀ hx.1.ne']
      congr 1
      omega
    have hr : pG / pF ≤ K * Real.sqrt b := by
      apply (div_le_iff₀ hpF).mpr
      exact hmass
    calc
      _ = (pG / pF) * (x ^ ((n : ℤ) - 1 - j) * ((G x).re / (F x).re)) := by
        dsimp only [pF, pG]
        rw [hpower]
        field_simp [hcoeffF.ne', hGval.ne', hFval.ne', hx.1.ne', (zpow_pos hx.1 _).ne']
      _ ≤ (K * Real.sqrt b) * (x ^ ((n : ℤ) - 1 - j) * ((G x).re / (F x).re)) :=
        mul_le_mul_of_nonneg_right hr (mul_pos (zpow_pos hx.1 _) (div_pos hGval hFval)).le
      _ = _ := by ring
  · refine ⟨1, C, n₀, zero_lt_one, hC, hn₀, ?_⟩
    intro P
    exact (hex ⟨P⟩).elim

/-- The residual is a formal series, with its value at the saddle given by its
coefficient sum. No extension beyond the saddle or strict positivity is required.
The paper's exponent is obtained by taking index n minus the cusp deficit. -/
theorem sublinear_coefficient_ratio_all_indices (D : ℝ) (hD : 0 < D) :
    ∃ K C : ℝ, ∃ n₀ : ℕ, 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (g n b H : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        1 ≤ b → 1 ≤ H → (g : ℝ) / (D * (b : ℝ)) ≤ H →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          ∀ R : PowerSeries ℝ, (∀ i, 0 ≤ PowerSeries.coeff i R) →
            ∀ y : ℝ, HasSum (fun i => PowerSeries.coeff i R * x ^ i) y →
            ∀ j : ℕ, PowerSeries.coeff j (realTaylor (fun z => universalV P z ^ H) * R) /
              realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
              K * Real.sqrt b * x ^ ((n : ℤ) - 1 - j) *
                ((universalV P x ^ H).re * y / markedF P g 1 x) := by
  obtain ⟨K, C, n₀, hK, hC, hn₀, h⟩ := universal_power_ratio D hD
  refine ⟨K, C, n₀, hK, hC, hn₀, ?_⟩
  intro P g n b H hn hg hb hH he x hx hs R hR y hy j
  have hpower := h P g n b H hn hg hb hH he x hx hs
  have hV := (universal_power_pos P H x hx).1
  have hF := GraphCoefficient.marked_real_positive P g 1 (by decide) x hx
  let A := K * Real.sqrt b * x ^ ((n : ℤ) - 1 - j) *
    ((universalV P x ^ H).re / markedF P g 1 x)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (zpow_pos hx.1 _).le)
    (div_pos hV hF).le
  have hsum : ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i R * x ^ i ≤ y :=
    (hy.summable.sum_le_tsum _ (fun i _ => mul_nonneg (hR i) (pow_nonneg hx.1.le i))).trans_eq
      hy.tsum_eq
  rw [mul_comm _ R, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  calc
    _ ≤ A * ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i R * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hshift : (n : ℤ) - 1 - ↑(j - i) = (n : ℤ) - 1 - j + i := by omega
      simp only [realTaylor_coeff, mul_div_assoc]
      apply (mul_le_mul_of_nonneg_left (hpower (j - i)) (hR i)).trans
      rw [hshift, zpow_add₀ hx.1.ne', zpow_natCast]
      dsimp only [A]
      exact le_of_eq (by ring)
    _ ≤ A * y := mul_le_mul_of_nonneg_left hsum hA
    _ = _ := by dsimp only [A]; ring

end WP.V5.Stage1.CriticalMovingNumerics
