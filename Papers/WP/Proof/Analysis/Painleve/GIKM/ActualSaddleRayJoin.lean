import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRadialPhaseDecrease
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGeometry

/-! A fixed geometric join from each original saddle arm into an interior normalization ray. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveSpectralConeActual
open scoped Topology ComplexConjugate

/-- The actual saddle contour scales linearly in the physical deformation scale. -/
theorem saddleContour_scale_unit (a q : ℝ) : saddleContour a q = (a : ℂ) * saddleContour 1 q := by
  unfold saddleContour
  push_cast
  ring

/-- A fixed join simultaneously has the original inside angle and the radial phase slope. -/
theorem exists_original_saddle_radial_join : ∃ Q θ R : ℝ,
    1 < Q ∧ 24 ≤ R ∧ 0 < θ ∧ θ < 2 * Real.pi / 5 ∧
      Real.cos (5 * θ / 2) ≤ -(1 / 2) ∧ Q ≤ Real.sqrt R ∧
      spectralConeRay R θ = saddleContour 1 (-Q) := by
  let θ (q : ℝ) := (saddleContour 1 (-q)).arg
  have hθ : Tendsto θ atTop (𝓝 (2 * Real.pi / 5)) :=
    (saddleContour_arg_atBot (by norm_num)).comp tendsto_neg_atTop_atBot
  have hCos : Tendsto (fun q => Real.cos (5 * θ q / 2)) atTop (𝓝 (-1)) := by
    have h := Real.continuous_cos.continuousAt.tendsto.comp ((hθ.const_mul 5).div_const 2)
    rw [show 5 * (2 * Real.pi / 5) / 2 = Real.pi by ring, Real.cos_pi] at h
    exact h
  obtain ⟨Q, hQ, hCQ⟩ := ((eventually_ge_atTop (5 : ℝ)).and
    (hCos.eventually_lt_const (by norm_num : (-1 : ℝ) < -(1 / 2)))).exists
  let z := saddleContour 1 (-Q)
  let R := ‖z‖
  have hQ₀ : 0 < Q := by linarith
  have hIm : 0 < z.im := (saddleContour_downward (by norm_num) hQ₀).2
  have hR : 24 ≤ R := calc
    _ ≤ 6 * |-Q| := by rw [abs_neg, abs_of_pos hQ₀]; linarith
    _ ≤ R := by simpa only [mul_one] using saddleContour_norm_lower (a := 1) (by norm_num) (-Q)
  have hRSqrt : Q ≤ Real.sqrt R := by
    apply (Real.le_sqrt hQ₀.le (by positivity)).mpr
    have h := im_le_norm z
    change (saddleContour 1 (-Q)).im ≤ R at h
    rw [saddleContour_im] at h
    have hp := saddleP_ge_abs (-Q)
    rw [abs_neg, abs_of_pos hQ₀] at hp
    have hm := mul_le_mul_of_nonneg_right hp hQ₀.le
    nlinarith only [h, hm, sq_nonneg Q]
  have hPos : 0 < θ Q := by
    apply lt_of_le_of_ne (arg_nonneg_iff.mpr hIm.le)
    intro he
    exact hIm.ne' (arg_eq_zero_iff.mp he.symm).2
  have hAbs := saddleContour_abs_arg_lt_cone_end (a := 1) (by norm_num) (-Q)
  change |θ Q| < 2 * Real.pi / 5 at hAbs
  rw [abs_of_pos hPos] at hAbs
  refine ⟨Q, θ Q, R, by linarith, hR, hPos, hAbs, hCQ.le, hRSqrt, ?_⟩
  rw [spectralConeRay, mul_comm I]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The two reflected joins at any scale retain the exact physical saddle point. -/
theorem saddleContour_radial_join_scale {Q θ R : ℝ}
    (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) (a : ℝ) :
    spectralConeRay (a * R) θ = saddleContour a (-Q) ∧
      spectralConeRay (a * R) (-θ) = saddleContour a Q := by
  have hUpper : spectralConeRay (a * R) θ = saddleContour a (-Q) := by
    rw [saddleContour_scale_unit a, ← hJoin, spectralConeRay, spectralConeRay, ofReal_mul, mul_assoc]
  have hConj := congrArg (conj : ℂ → ℂ) hUpper
  rw [saddleContour_conj, conj_conj] at hConj
  have hRay : conj (spectralConeRay (a * R) θ) = spectralConeRay (a * R) (-θ) := by
    rw [spectralConeRay, spectralConeRay, map_mul, conj_ofReal, ← exp_conj, map_mul,
      conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]
  exact ⟨hUpper, hRay ▸ hConj⟩

end WP.Analysis.PainleveKapaevSaddleActual
