import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleCentralBounds
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedUniformBound

/-! Match the exact recessive eigenbasis to the physical central gauge at the original join. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

private theorem branchGaugeInv_mul_exactRelative_mul_branchGauge (a : ℝ) {z : ℂ}
    (hw : z + 2 * (a : ℂ) ≠ 0) :
    let w := z + 2 * (a : ℂ)
    let p := saddleExactModeRelativeScale 0 a z
    let s := saddleExactModeRelativeShear 0 a z
    branchGaugeInv w * saddleExactModeRelativeGauge 0 a z * branchGauge w =
      infinityUnit * !![p, s / branchRoot w; 0, 1] * infinityUnit := by
  let w := z + 2 * (a : ℂ)
  let q := branchQuarter w
  have hq : q ≠ 0 := branchQuarter_ne_zero hw
  have hq2 : q ^ 2 = branchRoot w := branchQuarter_sq w
  have hq' : branchQuarter (z + (a : ℂ) * 2) ≠ 0 := by
    simpa only [mul_comm (a : ℂ) 2, q, w] using hq
  dsimp only
  rw [← hq2]
  unfold branchGauge branchGaugeInv saddleExactModeRelativeGauge
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc _ _ infinityUnit, ← mul_assoc _ _ infinityUnit]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, w, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [show branchQuarter w ≠ 0 from hq, hq'] <;> ring_nf
  all_goals first
    | exact mul_inv_cancel₀ hq'
    | rw [mul_comm (branchQuarter (z + (a : ℂ) * 2)), mul_assoc, mul_inv_cancel₀ hq', mul_one]

/-- The bounded original tail columns give bounded original central initial conditions. -/
theorem eventually_originalSaddleCentral_initial_bound {Q θ R σ : ℝ}
    (hQ : 1 ≤ Q) (hR : 24 ≤ R) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5)
    (hc : Real.cos (5 * θ / 2) ≤ -(1 / 2)) (hSqrt : Q ≤ Real.sqrt R)
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ a : ℝ in atTop, ∀ i, ‖originalSaddleCentralMatrix a σ 0 i 0‖ ≤ 64 := by
  obtain ⟨C, hC, hRates⟩ := exists_actualSaddleSpectralData_uniform_rates
  filter_upwards [hRates, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * C),
    eventually_original_joined_tail_admissibility (θ := θ) hR hSqrt hσ,
    eventually_originalSaddleJoined_first_column_bound hQ hR hθ hθ' hc hSqrt hJoin hσ]
      with a hData ha hCA hAdm hBound i
  let z := saddleJoinedPath a Q θ R σ 1
  let w := z + 2 * (a : ℂ)
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY 0 x
  let d := saddleSpectralModelEigenvalue a z
  let S := 1 + saddleSpectralDiscriminantError 0 a / d ^ 2
  let p := saddleExactModeRelativeScale 0 a z
  let s := saddleExactModeRelativeShear 0 a z
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  let B := originalSaddleJoinedMatrix a Q θ R σ 1
  have ha₀ : 0 < a := by linarith
  have ha₁ : 1 ≤ a := by linarith
  have hEq : saddleCentralPath a σ 0 = z := by
    simp [z, saddleJoinedPath, hQ, saddleCentralPath]
  have hSlit : w ∈ slitPlane := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R)
    (t := 1) ha₀ hθ hθ' hσ
  have hw : w ≠ 0 := slitPlane_ne_zero hSlit
  have hYlower : a / 4 ≤ ‖z - y‖ := by
    simpa [z, x, y] using (hAdm 1 le_rfl).1
  have hy : z - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < a / 4).trans_le hYlower)
  have hp₀ : p ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hAdm 1 le_rfl).2.2.2)
  have hd : a ≤ ‖d‖ := by
    have ht := saddleJoinedPath_spectral_gap (θ := θ) ha₀ hR hSqrt hσ
      (show (1 : ℝ) ≤ 1 by rfl)
    have hs : 1 ≤ Real.sqrt (a / 2) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
    exact (le_mul_of_one_le_right ha₀.le hs).trans (by simpa [z, d] using ht)
  have hS : ‖S‖ ≤ 2 := by
    have hE : ‖saddleSpectralDiscriminantError 0 a / d ^ 2‖ ≤ 1 := by
      rw [norm_div, norm_pow]
      apply (div_le_one (sq_pos_of_pos (ha₀.trans_le hd))).2
      have h := hData.2.2.2.trans (div_le_self hC.le (one_le_pow₀ ha₁))
      have hs := pow_le_pow_left₀ ha₀.le hd 2
      have hsq : a ≤ a ^ 2 := le_self_pow₀ ha₁ (by decide)
      exact h.trans ((by linarith : C ≤ a).trans (hsq.trans hs))
    exact (norm_add_le 1 _).trans (by rw [norm_one]; linarith)
  have hRatio : ‖(z - (a : ℂ)) / (z - y)‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy)]
    have hY := hData.2.1.trans (div_le_self hC.le (one_le_pow₀ ha₁))
    have hh : ‖y - (a : ℂ)‖ ≤ ‖z - y‖ :=
      hY.trans ((by linarith : C ≤ a / 4).trans hYlower)
    have h := norm_add_le (z - y) (y - (a : ℂ))
    rw [sub_add_sub_cancel] at h
    linarith
  have hp : ‖p‖ ≤ 4 := by
    unfold p saddleExactModeRelativeScale
    rw [norm_mul]
    have hRoot : ‖branchRoot S‖ ≤ 2 := by
      rw [norm_branchRoot_eq_sqrt_norm]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hS.trans (by norm_num)⟩
    exact (mul_le_mul hRatio hRoot (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hwNorm : 1 ≤ ‖branchRoot w‖ := by
    have hGap := (saddleJoinedPath_turning_gaps (θ := θ) ha₀ hR hSqrt hσ
      (show (1 : ℝ) ≤ 1 by rfl)).2
    have hh : a / 2 ≤ ‖w‖ := by simpa [w, z] using hGap
    rw [norm_branchRoot_eq_sqrt_norm]
    exact (Real.le_sqrt (by norm_num) (norm_nonneg _)).2 (by linarith)
  have hs : ‖s / branchRoot w‖ ≤ 1 := by
    rw [norm_div, div_le_one (zero_lt_one.trans_le hwNorm)]
    refine le_trans ?_ hwNorm
    unfold s saddleExactModeRelativeShear
    rw [norm_div, norm_neg, norm_mul, Complex.norm_two]
    apply (div_le_one (by positivity : 0 < 2 * ‖z - y‖)).2
    have hV := hData.2.2.1.trans (div_le_self hC.le ha₁)
    linarith
  let A : Mat2 := !![p, s / branchRoot w; 0, 1]
  have hA (i j : Fin 2) : ‖A i j‖ ≤ 4 := by
    fin_cases i <;> fin_cases j
    · exact hp
    · exact hs.trans (by norm_num)
    · norm_num [A]
    · norm_num [A]
  have hConj (i j : Fin 2) : ‖(infinityUnit * A * infinityUnit) i j‖ ≤ 16 :=
    (infinityUnit_bounded_conjugacy (by norm_num) hA i j).trans_eq (by norm_num)
  have hChange : originalSaddleCentralMatrix a σ 0 = (infinityUnit * A * infinityUnit) * B := by
    have hInv := (actualSaddleSpectralModeFrame_inverse hw hy hp₀).2
    have hBasis := actualSaddleSpectralModeFrame_factor 0 a hw hy
    rw [← branchGaugeInv_mul_exactRelative_mul_branchGauge a hw]
    change exp (-kapaevG a (saddleCentralPath a σ 0)) •
      (branchGaugeInv (saddleCentralPath a σ 0 + 2 * (a : ℂ)) * F (saddleCentralPath a σ 0)) =
        (branchGaugeInv w * saddleExactModeRelativeGauge 0 a z * branchGauge w) *
          (exp (-kapaevG a z) • (actualSaddleSpectralModeFrameInv 0 a z * F z))
    rw [hEq, Matrix.mul_smul, mul_assoc (branchGaugeInv w), ← hBasis, mul_assoc,
      ← mul_assoc (actualSaddleSpectralModeFrame 0 a z), hInv, one_mul]
  have hBi (j : Fin 2) : ‖B j 0‖ ≤ 2 := by
    fin_cases j
    · exact (hBound 1 le_rfl).1
    · exact (hBound 1 le_rfl).2.trans (by norm_num)
  rw [hChange, Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul (hConj i 0) (hBi 0) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)
  have h2 := mul_le_mul (hConj i 1) (hBi 1) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)
  linarith only [h1,h2]

end WP.Analysis.PainleveKapaevSaddleActual
