import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMovingNodalGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNegativeDerivative

/-! The actual outgoing deformation coefficient at the moving double turning point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private lemma tendsto_cast_inv_pow {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ => ((t : ℂ) ^ n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => (s : ℂ)) 0 := continuous_ofReal.continuousAt
    simpa only [ofReal_inv, ofReal_zero, Function.comp_def] using
      hc.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  simpa only [inv_pow, zero_pow hn] using h.pow n

private lemma tendsto_actualY_diff_negative :
    Tendsto (fun a : ℝ => actualKapaevY 0 (-6 * (a : ℂ) ^ 2) - (a : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := actualKapaevY_negative_ray_bound
  let R := (6 : ℝ) ^ (-1 / 5 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have ha : Tendsto (fun a : ℝ => 6 * R * a ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (mul_pos (by norm_num) hR)
  have hB := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp ha).const_mul C
  rw [mul_zero] at hB
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hC.mono fun _ h => h.2) hB

private lemma tendsto_actualDerivative_negative :
    Tendsto (fun a : ℝ => deriv (actualKapaevY 0) (-6 * (a : ℂ) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := actualKapaevY_negative_ray_derivative_bound
  have hB : Tendsto (fun a : ℝ => C * a⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hC hB)

private lemma movingNodalParameter_eq (b : ℝ) :
    nodalDeformationPath (b : ℂ) = -6 * ((b ^ 4 : ℝ) : ℂ) ^ 2 := by
  unfold nodalDeformationPath
  rw [ofReal_pow, ← pow_mul]

private lemma one_add_normalized_diff (A : ℂ) {c : ℂ} (hc : c ≠ 0) :
    1 + (A - c) * c⁻¹ = A / c := by field_simp; ring

private lemma tendsto_actualMovingNormalizedY :
    Tendsto (fun b : ℝ => actualKapaevY 0 (nodalDeformationPath (b : ℂ)) / (b : ℂ) ^ 4) atTop
      (𝓝 1) := by
  have hD := tendsto_actualY_diff_negative.comp (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0))
  have hD' : Tendsto (fun b : ℝ => actualKapaevY 0 (nodalDeformationPath (b : ℂ)) - (b : ℂ) ^ 4)
      atTop (𝓝 0) := by
    change Tendsto (fun b : ℝ => actualKapaevY 0 (-6 * ((b ^ 4 : ℝ) : ℂ) ^ 2) -
      ((b ^ 4 : ℝ) : ℂ)) atTop (𝓝 0) at hD
    apply hD.congr
    intro b
    rw [movingNodalParameter_eq, ofReal_pow]
  have hS := (hD'.mul (tendsto_cast_inv_pow (by decide : (4 : ℕ) ≠ 0))).const_add (1 : ℂ)
  rw [zero_mul, add_zero] at hS
  exact hS.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb =>
    one_add_normalized_diff _ (pow_ne_zero 4 (ofReal_ne_zero.mpr hb.ne')))

/-- The leading regular coefficient is the limit of the same original moving Lax matrix. -/
theorem tendsto_actualMovingNodalCoefficient (p : ℂ) :
    Tendsto (fun b : ℝ => (10 * (b : ℂ) ^ 9)⁻¹ • actualMovingNodalCoefficient 0 p (b : ℂ))
      atTop (𝓝 (movingNodalLeadingCoefficient p)) := by
  let y (b : ℝ) := actualKapaevY 0 (nodalDeformationPath (b : ℂ)) / (b : ℂ) ^ 4
  let w (b : ℝ) := deriv (actualKapaevY 0) (nodalDeformationPath (b : ℂ))
  let d (b : ℝ) := (4 * p / 10) * (w b * ((b : ℂ) ^ 6)⁻¹) + (1 / 10 : ℂ) * ((b : ℂ) ^ 10)⁻¹
  let top (z : ℂ) := (1 / 10 : ℂ) *
    (4 * p * (2 * p ^ 2 + 2 * z * p - 6 + 2 * z ^ 2) - 48 * (p + 2 * z))
  let bot (z : ℂ) := (1 / 10 : ℂ) * (8 * p * (p - z) - 48)
  let E (b : ℝ) : Mat2 := !![-d b, top (y b); bot (y b), d b]
  have hY : Tendsto y atTop (𝓝 1) := tendsto_actualMovingNormalizedY
  have hW : Tendsto w atTop (𝓝 0) := by
    simpa only [Function.comp_def, w, movingNodalParameter_eq] using
      tendsto_actualDerivative_negative.comp (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0))
  have hD : Tendsto d atTop (𝓝 0) := by
    simpa only [d, zero_mul, mul_zero, add_zero] using
      ((hW.mul (tendsto_cast_inv_pow (by decide : (6 : ℕ) ≠ 0))).const_mul (4 * p / 10)).add
        ((tendsto_cast_inv_pow (by decide : (10 : ℕ) ≠ 0)).const_mul (1 / 10 : ℂ))
  have hTop : Continuous top := by dsimp only [top]; fun_prop
  have hBot : Continuous bot := by dsimp only [bot]; fun_prop
  have hE : Tendsto E atTop (𝓝 (movingNodalLeadingCoefficient p)) := by
    rw [show movingNodalLeadingCoefficient p = (!![0, top 1; bot 1, 0] : Mat2) by
      rw [movingNodalLeadingCoefficient_eq]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.smul_apply]
      · change (1 / 10 : ℂ) * (4 * p * (2 * p ^ 2 + 2 * p - 4) - 48 * (p + 2)) = top 1
        dsimp only [top]
        ring
      · change (1 / 10 : ℂ) * (8 * p * (p - 1) - 48) = bot 1
        rfl
      · simp [Matrix.smul_apply]]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · change Tendsto (fun b => -d b) atTop (𝓝 (0 : ℂ))
      simpa only [neg_zero] using hD.neg
    · change Tendsto (fun b => top (y b)) atTop (𝓝 (top 1))
      exact (hTop.tendsto 1).comp hY
    · change Tendsto (fun b => bot (y b)) atTop (𝓝 (bot 1))
      exact (hBot.tendsto 1).comp hY
    · change Tendsto d atTop (𝓝 0)
      exact hD
  apply hE.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  have hB : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  rw [actualMovingNodalCoefficient_entries 0 p hB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, d, top, bot, y, w, Matrix.smul_apply, smul_eq_mul]
  all_goals field_simp [hB]

end WP.Analysis.PainleveKapaevSaddleActual
