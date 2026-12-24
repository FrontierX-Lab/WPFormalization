import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCorrectionLocallyBounded
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralFrameGrowth

/-! Global growth of the original divided Lax frame on its physical branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Metric Set PainleveKapaevActual PainleveSpectralActual
open PainleveInfinityActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private theorem norm_kapaevG_le_cubic_shift (z : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖kapaevG a z‖ ≤ (4 / 5 + 4 * a) * (1 + ‖z + 2 * (a : ℂ)‖) ^ 3 := by
  let u := z + 2 * (a : ℂ)
  let q := branchRoot u
  let t := ‖u‖
  have ht : 0 ≤ t := norm_nonneg _
  have hSq : ‖q‖ ^ 2 = t := by rw [← norm_pow, branchRoot_sq]
  have hNorm : ‖q‖ ≤ 1 + t := by
    nlinarith only [sq_nonneg (‖q‖ - 1), hSq, ht]
  have hC₁ : ‖q‖ ^ 5 ≤ (1 + t) ^ 3 := calc
    _ = ‖q‖ * t ^ 2 := by rw [← hSq]; ring
    _ ≤ (1 + t) * t ^ 2 := mul_le_mul_of_nonneg_right hNorm (sq_nonneg _)
    _ ≤ _ := by nlinarith only [ht, sq_nonneg t]
  have hC₂ : ‖q‖ ^ 3 ≤ (1 + t) ^ 3 := calc
    _ = ‖q‖ * t := by rw [← hSq]; ring
    _ ≤ (1 + t) * t := mul_le_mul_of_nonneg_right hNorm ht
    _ ≤ _ := by nlinarith only [ht, sq_nonneg t, pow_nonneg ht 3]
  rw [kapaevG_root_form]
  change ‖(4 / 5 : ℂ) * q ^ 5 - 4 * (a : ℂ) * q ^ 3‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_mul (4 * (a : ℂ)), norm_pow, norm_mul (4 : ℂ),
    norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  norm_num
  have h₁ := mul_le_mul_of_nonneg_left hC₁ (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have h₂ := mul_le_mul_of_nonneg_left hC₂ (by positivity : 0 ≤ 4 * a)
  change _ ≤ (4 / 5 + 4 * a) * (1 + t) ^ 3
  linarith only [h₁, h₂]

private theorem norm_shift_le_radius_mul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    1 + ‖z + 2 * (a : ℂ)‖ ≤ (1 + 2 * a) * (1 + ‖z‖) := by
  have h := norm_add_le z (2 * (a : ℂ))
  norm_num [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h
  nlinarith only [h, mul_nonneg ha (norm_nonneg z)]

/-- Each actual component of the divided correction has cubic exponential growth
with constants depending on the fixed deformation parameter and matching scale. -/
theorem exists_actualDividedCorrection_cubic_growth {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ actualDividedOffSupport a ρ,
      ‖actualKapaevDeformedCorrection a ρ x z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ 3) := by
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  let C : ℝ := ∑ k : Fin 5, 2 * ‖actualCyclicUpperFrame (kapaevDeformedFrameIndex k) x 0‖
  let S := spectralBudget 0 x 1
  let D := (4 / 5 + 4 * a) * (1 + 2 * a) ^ 3
  let M := 16 * ‖U‖ * C * ‖infinityUnit‖ * (1 + 2 * a)
  have ha := h.positiveScale.le
  have hS : 0 ≤ S := spectralBudget_nonneg 0 x (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨N, hN, hNbound⟩ := exists_actualDividedCorrection_bound_on_junction_disk h hx hZero
  refine ⟨max N M, S + D + 1, hN.trans (le_max_left _ _), by positivity, ?_⟩
  intro z hz
  let r := 1 + ‖z‖
  have hr : 1 ≤ r := le_add_of_nonneg_right (norm_nonneg _)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hR₀ : 0 ≤ r ^ 3 := pow_nonneg hr₀ _
  have hEx : 1 ≤ Real.exp ((S + D + 1) * r ^ 3) :=
    Real.one_le_exp (by positivity)
  by_cases hSmall : ‖z + 2 * (a : ℂ)‖ < a * ρ
  · have hR := mul_le_mul_of_nonneg_left h.radiusLeOne ha
    rw [mul_one] at hR
    have hK : z ∈ closedBall (-2 * (a : ℂ)) (4 * a) := by
      rw [mem_closedBall, dist_eq_norm,
        show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring]
      linarith
    exact (hNbound z hK hz).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right (hN.trans (le_max_left _ _)) hEx))
  · have hSize := le_of_not_gt hSmall
    have h1 : 1 ≤ ‖z + 2 * (a : ℂ)‖ := h.physicalRadius.trans hSize
    have hNZ := norm_pos_iff.mp (zero_lt_one.trans_le h1)
    obtain ⟨k, hk⟩ := exists_kapaevDeformedSpectralSector_of_offContour h.positiveScale
      (actualDividedOffSupport_off_spectral hz)
    have hF : ‖actualDeformedSpectralFrame a x z‖ ≤ C * Real.exp (S * r ^ 3) := by
      rw [actualDeformedSpectralFrame_eq h.positiveScale x hk]
      refine (norm_original_spectral_solution_le_cubic 0 x
        (actualCyclicUpperFrame_hasDerivAt _ hx) z).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (f := fun j : Fin 5 => 2 * ‖actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x 0‖)
          (fun _ _ => by positivity) (Finset.mem_univ k)) (Real.exp_pos _).le
    have hShift := norm_shift_le_radius_mul ha z
    have hPhase : ‖phaseDiagonal (-(kapaevG a z))‖ ≤ Real.exp (D * r ^ 3) := by
      apply (norm_phaseDiagonal_le_exp_norm _).trans
      rw [norm_neg]
      apply Real.exp_le_exp.mpr
      apply (norm_kapaevG_le_cubic_shift z ha).trans
      have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z + 2 * (a : ℂ)‖) hShift 3
      rw [mul_pow] at hb
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 / 5 + 4 * a)).trans_eq
        (by dsimp only [D, r]; ring)
    have hRexp : r ≤ Real.exp (r ^ 3) := by
      have hL : r ≤ r ^ 3 := by
        nlinarith only [hr, sq_nonneg (r - 1), mul_nonneg hr₀ (sq_nonneg (r - 1))]
      exact hL.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hGauge : ‖branchGaugeInv (z + 2 * (a : ℂ))‖ ≤
        2 * ‖infinityUnit‖ * (1 + 2 * a) * Real.exp (r ^ 3) := by
      refine (norm_branchGaugeInv_le_linear_radius h1).trans ?_
      have hb := (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)).trans hShift
      have hc := mul_le_mul_of_nonneg_left hRexp (show 0 ≤ 1 + 2 * a from by positivity)
      exact (mul_le_mul_of_nonneg_left (hb.trans hc) (by positivity : 0 ≤ 2 * ‖infinityUnit‖)).trans_eq
        (by ring)
    rw [actualKapaevDeformedCorrection, kapaevFiveComponentParametrix_eq_bare hSize,
      negative_adjugate_bareSaddle_eq hNZ]
    change ‖U * actualDeformedSpectralFrame a x z *
      (phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ)))‖ ≤ _
    have hLf : ‖U * actualDeformedSpectralFrame a x z‖ ≤
        2 * ‖U‖ * (C * Real.exp (S * r ^ 3)) :=
      (mat2_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hF (by positivity))
    have hRt : ‖phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ))‖ ≤
        2 * Real.exp (D * r ^ 3) * (2 * ‖infinityUnit‖ * (1 + 2 * a) * Real.exp (r ^ 3)) := by
      refine (mat2_norm_mul_le _ _).trans ?_
      gcongr
    refine (mat2_norm_mul_le _ _).trans ?_
    calc
      _ ≤ (2 * (2 * ‖U‖ * (C * Real.exp (S * r ^ 3)))) *
          (2 * Real.exp (D * r ^ 3) * (2 * ‖infinityUnit‖ * (1 + 2 * a) * Real.exp (r ^ 3))) := by
        gcongr
      _ = M * Real.exp ((S + D + 1) * r ^ 3) := by
        rw [show (S + D + 1) * r ^ 3 = (S * r ^ 3 + D * r ^ 3) + r ^ 3 by ring,
          Real.exp_add, Real.exp_add]
        dsimp only [M]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end WP.Analysis.PainleveKapaevSaddleActual
