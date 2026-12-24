import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleCentralEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleFiniteDampedTransport

/-! The original central residual has uniform coefficients after backward physical transport. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

theorem norm_branchRoot_eq_sqrt_norm (z : ℂ) : ‖branchRoot z‖ = Real.sqrt ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (branchRoot z)), ← norm_pow, branchRoot_sq]

private theorem norm_infinityUnit_entry_le_one (i j : Fin 2) : ‖infinityUnit i j‖ ≤ 1 := by
  have h : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    have hR : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hR
  fin_cases i <;> fin_cases j <;> simpa [infinityUnit, norm_neg] using h

theorem infinityUnit_bounded_conjugacy {A : Mat2} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) (i j : Fin 2) :
    ‖(infinityUnit * A * infinityUnit) i j‖ ≤ 4 * B := by
  have hFirst (i j : Fin 2) : ‖(infinityUnit * A) i j‖ ≤ 2 * B := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have hl := mul_le_mul (norm_infinityUnit_entry_le_one i 0) (hA 0 j) (norm_nonneg _) zero_le_one
    have hr := mul_le_mul (norm_infinityUnit_entry_le_one i 1) (hA 1 j) (norm_nonneg _) zero_le_one
    linarith
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  have hl := mul_le_mul (hFirst i 0) (norm_infinityUnit_entry_le_one 0 j) (norm_nonneg _) (by positivity)
  have hr := mul_le_mul (hFirst i 1) (norm_infinityUnit_entry_le_one 1 j) (norm_nonneg _) (by positivity)
  linarith

/-- The exact physical central residual after multiplication by the actual arm velocity. -/
theorem exists_eventually_originalSaddleCentral_residual_bound {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℝ in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, ‖originalSaddleCentralResidual a σ t i j‖ ≤ K := by
  have hCompact := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
    (continuous_norm.comp (saddleContour_continuous 1))
  obtain ⟨B, hB⟩ := hCompact.bddAbove
  obtain ⟨C, hC, hRates⟩ := exists_actualSaddleSpectralData_uniform_rates
  let L := max B 1
  let J := 2 * C * (L + C + 3)
  let K := 180 * (4 * J + 1)
  have hL : 1 ≤ L := le_max_right _ _
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [hRates, eventually_ge_atTop (1 : ℝ)] with a hData ha t ht i j
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let q := -σ * (1 - t)
  let z := saddleCentralPath a σ t
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY 0 x
  let v := deriv (actualKapaevY 0) x
  let w := z + 2 * (a : ℂ)
  let u := branchRoot w
  have hσnorm : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq : |q| ≤ 1 := by
    change |-σ * (1 - t)| ≤ 1
    rw [abs_mul, abs_neg, hσnorm, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  have hz : ‖z‖ ≤ L * a := by
    have hq' := abs_le.mp hq
    have h := (hB ⟨q, hq', rfl⟩).trans (le_max_left B 1)
    change ‖saddleContour a q‖ ≤ _
    rw [saddleContour_scale_unit, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha₀]
    change ‖saddleContour 1 q‖ ≤ L at h
    exact (mul_le_mul_of_nonneg_left h ha₀.le).trans_eq (mul_comm a L)
  have hw : 3 * a ≤ ‖w‖ := by
    have h := saddleContour_re_lower ha₀ q
    have hRe : w.re = (saddleContour a q).re + 2 * a := by
      simp [w, z, q, saddleCentralPath, Complex.mul_re]
    have h' := Complex.re_le_norm w
    linarith
  have hwUp : ‖w‖ ≤ (L + 2) * a := by
    have h : ‖(2 : ℂ) * (a : ℂ)‖ = 2 * a := by
      rw [norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs, abs_of_pos ha₀]
    have hh := (norm_add_le z (2 * (a : ℂ))).trans (add_le_add hz h.le)
    change ‖w‖ ≤ L * a + 2 * a at hh
    linarith only [hh, show (L + 2) * a = L * a + 2 * a by ring]
  have hu : 1 ≤ ‖u‖ := by
    rw [norm_branchRoot_eq_sqrt_norm]
    exact (Real.le_sqrt (by norm_num) (norm_nonneg _)).mpr (by linarith)
  have huUp : ‖u‖ ≤ (L + 2) * a := by
    rw [norm_branchRoot_eq_sqrt_norm]
    have h₁ : 1 ≤ (L + 2) * a := by nlinarith [mul_nonneg (show 0 ≤ L + 1 by linarith) (sub_nonneg.mpr ha)]
    exact (Real.sqrt_le_sqrt hwUp).trans (Real.sqrt_le_self_iff.mpr (Or.inr h₁))
  have hY : ‖y - (a : ℂ)‖ ≤ C / a ^ 4 := hData.2.1
  have hV : ‖v‖ ≤ C / a := hData.2.2.1
  have hy : ‖y‖ ≤ (C + 1) * a := by
    have h : ‖y‖ ≤ ‖y - (a : ℂ)‖ + a := by
      simpa only [sub_add_cancel, norm_real, Real.norm_eq_abs, abs_of_pos ha₀] using
        norm_add_le (y - (a : ℂ)) (a : ℂ)
    have hpow : 1 ≤ a ^ 4 := one_le_pow₀ ha
    have hCa := (hY.trans (div_le_self hC.le hpow)).trans (le_mul_of_one_le_right hC.le ha)
    linarith only [h.trans (add_le_add hCa (le_refl a)), show (C + 1) * a = C * a + a by ring]
  have hSum : ‖z + y + (a : ℂ)‖ ≤ (L + C + 2) * a := by
    have h := (norm_add_le z y).trans (add_le_add hz hy)
    have h' := (norm_add_le (z + y) (a : ℂ)).trans (add_le_add h
      (show ‖(a : ℂ)‖ ≤ a by rw [norm_real, Real.norm_eq_abs, abs_of_pos ha₀]))
    linarith only [h', show (L + C + 2) * a = L * a + (C + 1) * a + a by ring]
  have hA : ‖2 * (y - (a : ℂ)) * (z + y + a) / u‖ ≤ J / a := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two]
    have hN : 2 * ‖y - (a : ℂ)‖ * ‖z + y + (a : ℂ)‖ ≤
        2 * (C / a ^ 4) * ((L + C + 2) * a) := by gcongr
    calc
      _ ≤ 2 * (C / a ^ 4) * ((L + C + 2) * a) / 1 :=
        div_le_div₀ (by positivity) hN zero_lt_one hu
      _ = (2 * C * (L + C + 2)) / a ^ 3 := by field_simp [ha₀.ne']
      _ ≤ J / a := div_le_div₀ hJ (by dsimp [J]; nlinarith only [hC.le]) ha₀ (le_self_pow₀ ha (by decide))
  have hD : ‖-2 * (y - (a : ℂ)) * u‖ ≤ J / a := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_two]
    calc
      _ ≤ 2 * (C / a ^ 4) * ((L + 2) * a) := by gcongr
      _ = (2 * C * (L + 2)) / a ^ 3 := by field_simp [ha₀.ne']
      _ ≤ J / a := div_le_div₀ hJ (by dsimp [J]; nlinarith only [hC.le, sq_nonneg C])
        ha₀ (le_self_pow₀ ha (by decide))
  have hV' : ‖v‖ ≤ J / a := hV.trans (div_le_div_of_nonneg_right (by
    have : 1 ≤ 2 * (L + C + 3) := by linarith
    dsimp [J]
    nlinarith only [mul_le_mul_of_nonneg_left this hC.le]) ha₀.le)
  let A : Mat2 := !![-v, 2 * (y - a) * (z + y + a) / u; -2 * (y - a) * u, v]
  have hEntry (i j : Fin 2) : ‖A i j‖ ≤ J / a := by
    fin_cases i <;> fin_cases j
    · simpa [A] using hV'
    · exact hA
    · exact hD
    · exact hV'
  have hP : ‖(1 / (4 * w) : ℂ)‖ ≤ 1 / a := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left zero_le_one ha₀ (by linarith only [hw, ha₀])
  have hσ1 (i j : Fin 2) : ‖sigma1 i j‖ ≤ 1 := by fin_cases i <;> fin_cases j <;> simp [sigma1]
  have hR : ‖originalSaddleCentralGaugeResidual a z i j‖ ≤ (4 * J + 1) / a := by
    unfold originalSaddleCentralGaugeResidual
    rw [actualSaddleLaxResidual_shifted_gauge 0 a (saddleCentralPath_shift_mem_slit ha₀)]
    change ‖(infinityUnit * A * infinityUnit) i j - (1 / (4 * w)) * sigma1 i j‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hh := infinityUnit_bounded_conjugacy (div_nonneg hJ ha₀.le) hEntry i j
    have hp := mul_le_mul hP (hσ1 i j) (norm_nonneg _) (by positivity : 0 ≤ 1 / a)
    simpa only [mul_one, add_div, ← mul_div_assoc] using add_le_add hh hp
  have hSpeed : ‖saddleCentralVelocity a σ t‖ ≤ 180 * a := by
    unfold saddleCentralVelocity
    rw [norm_mul, norm_real, Real.norm_eq_abs, hσnorm, one_mul]
    refine (saddleContourDeriv_bound ha₀ q).trans ?_
    have hq' : 1 + |q| ≤ 2 := by linarith
    have h := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 90 * a by positivity)
    convert h using 1 <;> ring
  change ‖saddleCentralVelocity a σ t * originalSaddleCentralGaugeResidual a z i j‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul hSpeed hR (norm_nonneg _) (by positivity)).trans_eq ?_
  dsimp [K]
  field_simp [ha₀.ne']

end WP.Analysis.PainleveKapaevSaddleActual
