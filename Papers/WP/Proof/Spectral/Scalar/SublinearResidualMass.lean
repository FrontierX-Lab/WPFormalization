import Papers.WP.Proof.Spectral.Scalar.SublinearPositiveResidual

/-! Uniform point masses preceding equation (S.4), including residuals which
only converge at the specified saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open WP.Analysis WP.PositiveConvolution Set MeasureTheory

private theorem power_real_value (P : PsiTheory) (H : ℕ)
    (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (universalV P x ^ H).re ∧ (universalV P x ^ H).re = ‖universalV P x‖ ^ H := by
  obtain ⟨hVp, hVi⟩ := universalV_positive_real P x ⟨hx.1.le, hx.2⟩
  have hV : universalV P x = ((universalV P x).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hVi)
  rw [hV, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hVp]
  exact ⟨pow_pos hVp _, rfl⟩

set_option maxHeartbeats 1000000 in
-- Bound the same normalized Fourier integral by the constant and Gaussian integrals.
private theorem power_mass_min (P : PsiTheory) (b : ℝ) (hb : 0 < b) (hbc : b < xCritical) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ioc (0 : ℝ) b, ∀ H : ℕ, 1 ≤ H → ∀ j : ℕ,
      realCoeff (fun z => universalV P z ^ H) j * x ^ j ≤
        min 1 (M / Real.sqrt ((H : ℝ) * x)) * (universalV P x ^ H).re := by
  obtain ⟨B, _, hB, _, hpars⟩ := compact_parameter_upper_bounds P b hb.le hbc
  let κ := 2 / (B ^ 2 * Real.pi ^ 2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let M := (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / κ)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro x hx H hH j
  have hxi : x ∈ Ioo 0 xCritical := ⟨hx.1, hx.2.trans_lt hbc⟩
  obtain ⟨hp, he⟩ := power_real_value P H x hxi
  have hH' : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHx : 0 < (H : ℝ) * x := mul_pos hH' hx.1
  let k := κ * ((H : ℝ) * x)
  have hk := mul_pos hκ hHx
  change 0 < k at hk
  let f := fun θ : ℝ =>
    ‖universalV P ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / universalV P x‖ ^ H
  have hc : Continuous f :=
    (((universalV_circle_continuous P x hxi).div_const _).norm.pow H)
  have hpoint : realCoeff (fun z => universalV P z ^ H) j * x ^ j /
      (universalV P x ^ H).re ≤
      (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (-Real.pi)..Real.pi, f θ := by
    have h := realCoeff_normalized_circle_bound (fun z => universalV P z ^ H) xCritical x
      hx.1 hxi.2 ((universalV_analytic_disk P).pow H) hp j
    simpa only [f, he, norm_div, div_pow, norm_pow] using h
  apply (div_le_iff₀ hp).mp
  apply hpoint.trans
  have hθb (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) : f θ ≤ Real.exp (-k * θ ^ 2) := by
    simpa only [f, k, κ, mul_assoc] using universalV_gaussian_point_bound P x B hxi hB
      (hpars x ⟨hx.1.le, hx.2⟩).1 θ (abs_le.mpr hθ) H
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  apply le_min
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hπ (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
        volume (-Real.pi) Real.pi)
      (fun θ hθ => (hθb θ hθ).trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _))))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
    apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, inv_mul_cancel₀ (by positivity)]
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hπ (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun θ : ℝ => Real.exp (-k * θ ^ 2))).intervalIntegrable _ _)
      hθb
    apply (mul_le_mul_of_nonneg_left (hi.trans (gaussian_circle_integral_bound k hk))
      (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans
    dsimp only [M, k]
    rw [← div_div, Real.sqrt_div (by positivity), mul_div_assoc]

private theorem residual_mass_min (P : PsiTheory) (x T : ℝ) (hx : x ∈ Ioo 0 xCritical)
    (hT : 0 ≤ T) (H : ℕ)
    (h : ∀ j : ℕ, realCoeff (fun z => universalV P z ^ H) j * x ^ j ≤
      T * (universalV P x ^ H).re)
    (R : PowerSeries ℝ) (hR : ∀ i, 0 ≤ PowerSeries.coeff i R)
    (y : ℝ) (hy : HasSum (fun i => PowerSeries.coeff i R * x ^ i) y) (j : ℕ) :
    PowerSeries.coeff j (realTaylor (fun z => universalV P z ^ H) * R) * x ^ j /
      ((universalV P x ^ H).re * y) ≤ T := by
  have hU := (power_real_value P H x hx).1
  have hy0 : 0 ≤ y := by
    rw [← hy.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (hR i) (pow_nonneg hx.1.le i)
  rcases hy0.eq_or_lt with he | hpos
  · rw [← he, mul_zero, div_zero]
    exact hT
  apply (div_le_iff₀ (mul_pos hU hpos)).mpr
  have hsum : ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i R * x ^ i ≤ y :=
    (hy.summable.sum_le_tsum _ (fun i _ => mul_nonneg (hR i) (pow_nonneg hx.1.le i))).trans_eq
      hy.tsum_eq
  rw [mul_comm _ R, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_mul, ← mul_assoc T, mul_comm (T * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (mul_nonneg hT hU.le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [realTaylor_coeff]
  have he : x ^ j = x ^ i * x ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [he, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hR i) (pow_nonneg hx.1.le i))

set_option maxHeartbeats 1000000 in
-- The lower saddle bound and the power constraint yield a common constant for all indices.
/-- The two uniform inequalities preceding (S.4). A bound for every coefficient
also bounds the supremum, without requiring the existence of a maximizing index. -/
theorem sublinear_residual_mass_at_saddle (D : ℝ) (hD : 0 < D) :
    ∃ M K C : ℝ, ∃ n₀ : ℕ, 0 < M ∧ 0 < K ∧ 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (g n b H : ℕ), n₀ ≤ n → C * (n : ℝ) ≤ g →
        1 ≤ b → 1 ≤ H → (g : ℝ) / (D * (b : ℝ)) ≤ H →
        ∀ x ∈ Ioo (0 : ℝ) xCritical,
          (2 * (g : ℝ) - 1) * Psi x = (n : ℝ) - 1 →
          min 1 (M / Real.sqrt ((H : ℝ) * x)) ≤ K * Real.sqrt ((b : ℝ) / n) ∧
          ∀ R : PowerSeries ℝ, (∀ i, 0 ≤ PowerSeries.coeff i R) →
            ∀ y : ℝ, HasSum (fun i => PowerSeries.coeff i R * x ^ i) y →
            ∀ j : ℕ, PowerSeries.coeff j (realTaylor (fun z => universalV P z ^ H) * R) *
              x ^ j / ((universalV P x ^ H).re * y) ≤ min 1 (M / Real.sqrt ((H : ℝ) * x)) := by
  obtain ⟨_, C, n₀, x₀, _, _, hC, hn₀, hx₀, hxy, hyc, hparent⟩ := sublinear_parent_mass
  by_cases hex : Nonempty PsiTheory
  · obtain ⟨P₀⟩ := hex
    obtain ⟨M, hM, hmass⟩ := power_mass_min P₀ x₀ hx₀ (hxy.trans hyc)
    refine ⟨M, M * (4 * Real.sqrt D), C, n₀, hM, by positivity, hC, hn₀, ?_⟩
    intro P g n b H hn hg hb hH he x hx hs
    have hP : P = P₀ := P.eq_of_unique P₀
    subst P₀
    obtain ⟨hxl, _, hxu, _⟩ := hparent P g n hn hg x hx hs
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hg' : 0 < (g : ℝ) := (mul_pos (zero_lt_one.trans_le hC) hn').trans_le hg
    have hH' : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hHx := mul_pos hH' hx.1
    refine ⟨?_, residual_mass_min P x _ hx (le_min zero_le_one (by positivity)) H
      (hmass x ⟨hx.1, hxu⟩ H hH)⟩
    have hprod : (n : ℝ) ≤ 16 * D * b * ((H : ℝ) * x) := by
      calc
        _ ≤ x * (16 * (g : ℝ)) := (div_le_iff₀ (by positivity)).mp hxl
        _ ≤ x * (16 * ((H : ℝ) * (D * b))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos hD hb')).mp he) (by norm_num)) hx.1.le
        _ = _ := by ring
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * D * (b : ℝ)),
      Real.sqrt_mul (by positivity : 0 ≤ 16 * D),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)] at hsq
    norm_num at hsq
    apply (min_le_right _ _).trans
    rw [Real.sqrt_div hb'.le, ← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hHx) (Real.sqrt_pos.mpr hn')).mpr
    exact (mul_le_mul_of_nonneg_left hsq hM.le).trans_eq (by rw [Real.sqrt_mul hH'.le]; ring)
  · refine ⟨1, 1, C, n₀, zero_lt_one, zero_lt_one, hC, hn₀, ?_⟩
    intro P
    exact (hex ⟨P⟩).elim

end WP.V5.Stage1.CriticalMovingNumerics
