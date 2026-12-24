import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGeometry
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse
import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator

/-! Spectral rays away from both actual saddle ends stay proportionally separated. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveCauchyActual PainleveSpectralConeActual
open scoped Topology

private def rayUnit (θ : ℝ) : ℂ := exp (I * (θ : ℂ))

private lemma rayUnit_norm (θ : ℝ) : ‖rayUnit θ‖ = 1 := by
  simp [rayUnit, Complex.norm_exp, Complex.mul_re]

private lemma saddleContour_polar (a q : ℝ) :
    saddleContour a q = (‖saddleContour a q‖ : ℂ) * rayUnit (arg (saddleContour a q)) := by
  simpa only [rayUnit, mul_comm I] using (norm_mul_exp_arg_mul_I (saddleContour a q)).symm

private lemma norm_saddleContour_on_bounded_parameter_le {a M : ℝ} (ha : 0 < a)
    {q : ℝ} (hq : |q| ≤ M) :
    ‖saddleContour a q‖ ≤ 3 * a * (3 * (1 + M)) ^ 2 + 2 * a := by
  have hM : 0 ≤ M := (abs_nonneg q).trans hq
  have hV : ‖saddleV q‖ ≤ 3 * (1 + M) := by
    unfold saddleV
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (saddleP_ge_one q))]
    linarith only [saddleP_upper q, hq]
  unfold saddleContour
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_mul (2 : ℂ) (a : ℂ), Complex.norm_ofNat, Complex.norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hV 2) (show 0 ≤ 3 * a by positivity)) le_rfl

/-- Any spectral ray with direction distinct from both saddle ends is uniformly separated. -/
theorem exists_saddleContour_spectralRay_distance {a θ : ℝ} (ha : 0 < a)
    (hPos : exp (I * ((2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hNeg : exp (I * ((-2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ))) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop, ∀ q : ℝ,
      d * r ≤ ‖saddleContour a q - spectralConeRay r θ‖ := by
  let cPos := ‖rayUnit (2 * Real.pi / 5) - rayUnit θ‖
  let cNeg := ‖rayUnit (-2 * Real.pi / 5) - rayUnit θ‖
  have hcPos : 0 < cPos := norm_pos_iff.mpr (sub_ne_zero.mpr hPos)
  have hcNeg : 0 < cNeg := norm_pos_iff.mpr (sub_ne_zero.mpr hNeg)
  let d := min (1 / 2 : ℝ) (min (cPos / 4) (cNeg / 4))
  have hd : 0 < d := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hD : d ≤ 1 / 2 := min_le_left _ _
  have hDPos : d ≤ cPos / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hDNeg : d ≤ cNeg / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hC : Continuous (fun α : ℝ => ‖rayUnit α - rayUnit θ‖) := by unfold rayUnit; fun_prop
  have hLimPos : Tendsto (fun q => ‖rayUnit (arg (saddleContour a q)) - rayUnit θ‖) atBot
      (𝓝 cPos) := (hC.tendsto _).comp (saddleContour_arg_atBot ha)
  have hLimNeg : Tendsto (fun q => ‖rayUnit (arg (saddleContour a q)) - rayUnit θ‖) atTop
      (𝓝 cNeg) := (hC.tendsto _).comp (saddleContour_arg_atTop ha)
  obtain ⟨lo, hLo⟩ := eventually_atBot.mp
    (hLimPos.eventually_const_lt (show cPos / 2 < cPos by linarith only [hcPos]))
  obtain ⟨hi, hHi⟩ := eventually_atTop.mp
    (hLimNeg.eventually_const_lt (show cNeg / 2 < cNeg by linarith only [hcNeg]))
  let M := max |lo| |hi|
  let B := 3 * a * (3 * (1 + M)) ^ 2 + 2 * a
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2 * B)] with r hr hLarge
  have hRay (q : ℝ) (hq : 2 * d ≤ ‖rayUnit (arg (saddleContour a q)) - rayUnit θ‖) :
      d * r ≤ ‖saddleContour a q - spectralConeRay r θ‖ := by
    have hF := norm_ray_difference_ge_half_angle (rayUnit_norm (arg (saddleContour a q)))
      (rayUnit_norm θ) (norm_nonneg (saddleContour a q)) hr
    change ‖rayUnit (arg (saddleContour a q)) - rayUnit θ‖ / 2 *
      (‖saddleContour a q‖ + r) ≤
      ‖(‖saddleContour a q‖ : ℂ) * rayUnit (arg (saddleContour a q)) - spectralConeRay r θ‖ at hF
    rw [← saddleContour_polar] at hF
    refine le_trans ?_ hF
    gcongr
    · linarith only [hq]
    · exact le_add_of_nonneg_left (norm_nonneg _)
  intro q
  rcases le_or_gt q lo with hq | hq
  · exact hRay q (by linarith only [hLo q hq, hDPos])
  rcases le_or_gt hi q with hq' | hq'
  · exact hRay q (by linarith only [hHi q hq', hDNeg])
  have hM : |q| ≤ M := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le lo).trans hq.le), hq'.le.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
  have hB := norm_saddleContour_on_bounded_parameter_le ha hM
  have hNear := norm_sub_norm_le (spectralConeRay r θ) (saddleContour a q)
  have hN : ‖spectralConeRay r θ‖ = r := by
    change ‖(r : ℂ) * rayUnit θ‖ = r
    rw [norm_mul, rayUnit_norm, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [hN, norm_sub_rev] at hNear
  have hHalf : d * r ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right hD hr
  linarith only [hNear, hLarge, hB, hHalf]

end WP.Analysis.PainleveKapaevSaddleActual
