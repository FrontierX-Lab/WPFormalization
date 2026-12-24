import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyLocalMass
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCorrectionGrowth
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleEndpoint
import Papers.WP.Proof.Analysis.Painleve.GIKM.PlanarHolomorphicLocalMean

/-! Cubic exponential growth of the actual entire reconstructed remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual PainleveCauchyActual
open scoped Topology ENNReal Matrix.Norms.Elementwise

private theorem volume_unit_disk_center (p : ℂ) :
    (volume : Measure ℂ) (ball p 1) = (volume : Measure ℂ) (ball 0 1) := by
  have h : (fun z : ℂ => z + -p) ⁻¹' ball (0 : ℂ) 1 = ball p 1 := by
    ext z
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [← h]
  exact (measurePreserving_add_right (volume : Measure ℂ) (-p)).measure_preimage
    measurableSet_ball.nullMeasurableSet

/-- The actual entire remainder inherits a cubic exponential majorant
despite the integrable singularities of the original contour kernels. -/
theorem exists_actualDividedEntireRemainder_cubic_growth {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      EqOn F (fun z => actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedCauchySum a ρ x i j z) (actualDividedOffSupport a ρ) ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, ‖F z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ 3) := by
  obtain ⟨F, hF, hAgree⟩ := exists_entire_actualDividedCauchyRemainder_of_first_identity_jump
    h hx hZero i j
  obtain ⟨m, hm, hmfin, hMean⟩ := exists_planar_entire_mean_factor
  obtain ⟨A, B, hA, hB, hR⟩ := exists_actualDividedCorrection_cubic_growth h hx hZero
  obtain ⟨_, C, hC, hMass⟩ := actualDividedCauchySum_uniform_local_mass h hx hZero i j
  let V := (volume : Measure ℂ) (ball 0 1)
  let D := ENNReal.ofReal A * V + C
  have hV : V < ∞ :=
    (measure_mono ball_subset_closedBall).trans_lt ((isCompact_closedBall (0 : ℂ) 1).measure_lt_top)
  have hD : D < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV, hC⟩
  have hmR : 0 < m.toReal := ENNReal.toReal_pos hm.ne' hmfin.ne
  refine ⟨F, hF, hAgree, D.toReal / m.toReal, 8 * B, by positivity, by positivity, ?_⟩
  intro p
  let e := Real.exp (8 * B * (1 + ‖p‖) ^ 3)
  have he : 1 ≤ e := Real.one_le_exp (by positivity)
  have he' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal he
  let G (z : ℂ) := actualDividedCauchySum a ρ x i j z
  let ν := (volume : Measure ℂ).restrict (ball p 1)
  have hAE : ∀ᵐ z ∂ν, z ∈ ball p 1 ∧ z ∈ actualDividedOffSupport a ρ :=
    (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae (ae_mem_actualDividedOffSupport h.positiveScale))
  have hEnorm : ∀ᵐ z ∂ν, ‖F z‖ₑ ≤ ENNReal.ofReal (A * e) + ‖G z‖ₑ := by
    refine hAE.mono fun z ⟨hz, hOff⟩ => ?_
    have hDist := mem_ball.mp hz
    rw [dist_eq_norm] at hDist
    have hN : 1 + ‖z‖ ≤ 2 * (1 + ‖p‖) := by
      have hTrans : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - p) p
      linarith [norm_nonneg p]
    have hP : Real.exp (B * (1 + ‖z‖) ^ 3) ≤ e := by
      apply Real.exp_le_exp.mpr
      have hP' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 3) hB
      simpa only [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_left_comm B 8, ← mul_assoc] using hP'
    have hL := (((norm_le_pi_norm (actualKapaevDeformedCorrection a ρ x z i) j).trans
      (norm_le_pi_norm (actualKapaevDeformedCorrection a ρ x z) i)).trans (hR z hOff)).trans
        (mul_le_mul_of_nonneg_left hP hA)
    rw [hAgree hOff]
    change ‖actualKapaevDeformedCorrection a ρ x z i j - G z‖ₑ ≤ _
    apply enorm_sub_le.trans
    have hb' : ‖actualKapaevDeformedCorrection a ρ x z i j‖ₑ ≤ ENNReal.ofReal (A * e) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hL
    gcongr
  have hCore : m * ‖F p‖ₑ ≤ D * ENNReal.ofReal e := calc
    _ ≤ ∫⁻ z, ‖F z‖ₑ ∂ν := hMean F hF p
    _ ≤ ∫⁻ z, ENNReal.ofReal (A * e) + ‖G z‖ₑ ∂ν := lintegral_mono_ae hEnorm
    _ = ENNReal.ofReal (A * e) * V + ∫⁻ z, ‖G z‖ₑ ∂ν := by
      have hv : ν univ = V := by
        dsimp only [ν, V]
        rw [Measure.restrict_apply_univ, volume_unit_disk_center]
      rw [lintegral_add_left measurable_const, lintegral_const, hv]
    _ ≤ ENNReal.ofReal A * V * ENNReal.ofReal e + C := by
      rw [ENNReal.ofReal_mul hA, mul_right_comm (ENNReal.ofReal A) _ V]
      exact add_le_add_right (hMass p) _
    _ ≤ _ := by
      dsimp only [D]
      rw [add_mul]
      have hb' : C ≤ C * ENNReal.ofReal e := by
        simpa only [mul_one] using (mul_le_mul' (le_refl C) he')
      gcongr
  have hCoreR := ENNReal.toReal_mono (ENNReal.mul_ne_top hD.ne ENNReal.ofReal_ne_top) hCore
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hCoreR
  change ‖F p‖ ≤ D.toReal / m.toReal * e
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hmR).mpr
  rw [mul_comm]
  exact hCoreR

end WP.Analysis.PainleveKapaevSaddleActual
