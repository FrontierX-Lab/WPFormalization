import Papers.WP.Proof.Analysis.Painleve.GIKM.JunctionCauchyKernel

/-! The weighted integral bound for the actual cross-ray Cauchy kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex MeasureTheory Set

/-- For two distinct directions the actual cross-ray Cauchy kernel is
integrable against the inverse square-root weight in its other variable. -/
theorem cross_ray_cauchy_weight_integrable_and_bound
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ w) {s : ℝ} (hs : 0 < s) :
    let K (t : ℝ) := ‖((s : ℂ) * v - (t : ℂ) * w)⁻¹‖ * (Real.sqrt t)⁻¹
    IntegrableOn K (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, K t) ≤ (2 * Real.pi / ‖v - w‖) * (Real.sqrt s)⁻¹ := by
  let m := ‖v - w‖ / 2
  let K (t : ℝ) := ‖((s : ℂ) * v - (t : ℂ) * w)⁻¹‖ * (Real.sqrt t)⁻¹
  let H (t : ℝ) := (Real.sqrt t)⁻¹ / (s + t)
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvw))
  have hH : IntegrableOn H (Ioi 0) := by
    by_cases h : IntegrableOn H (Ioi 0)
    · exact h
    · have he := integral_halfLine_cauchy_weight hs
      change (∫ t, H t ∂volume.restrict (Ioi 0)) = _ at he
      rw [integral_undef h] at he
      exact ((div_pos Real.pi_pos (Real.sqrt_pos.mpr hs)).ne' he.symm).elim
  have hLe (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : K t ≤ m⁻¹ * H t := by
    have ht' : 0 < t := ht
    have hDen : m * (s + t) ≤ ‖(s : ℂ) * v - (t : ℂ) * w‖ :=
      norm_ray_difference_ge_half_angle hv hw hs.le ht'.le
    have hPos : 0 < m * (s + t) := mul_pos hm (add_pos hs ht')
    unfold K H
    rw [norm_inv, div_eq_mul_inv]
    calc
      _ ≤ (m * (s + t))⁻¹ * (Real.sqrt t)⁻¹ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hPos hDen) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by rw [mul_inv]; ring
  have hn (t : ℝ) : 0 ≤ K t := by
    dsimp [K]
    exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hMeas : Measurable K := by
    dsimp [K]
    fun_prop
  have hK : IntegrableOn K (Ioi 0) := by
    apply (hH.const_mul m⁻¹).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t)]
    exact hLe t ht
  refine ⟨hK, ?_⟩
  have hb := integral_mono_ae hK (hH.const_mul m⁻¹)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hLe t ht))
  rw [integral_const_mul] at hb
  change (∫ t : ℝ in Ioi 0, K t) ≤ _
  refine hb.trans_eq ?_
  change m⁻¹ * (∫ t : ℝ in Ioi 0, (Real.sqrt t)⁻¹ / (s + t)) = _
  rw [integral_halfLine_cauchy_weight hs]
  dsimp [m]
  ring

end WP.Analysis.PainleveCauchyActual
