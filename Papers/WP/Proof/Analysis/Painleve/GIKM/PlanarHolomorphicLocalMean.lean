import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The circle mean property controls the center by the planar local integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Complex MeasureTheory Metric Set
open scoped ENNReal Interval

private theorem angular_integral_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (Complex.polarCoord.symm (r, θ))) =
      (2 * Real.pi) • F 0 := by
  have hM := (show DiffContOnCl ℂ F (ball (0 : ℂ) |r|) from
    ⟨hF.differentiableOn, hF.continuous.continuousOn⟩).circleAverage
  have hPeriod := Real.circleAverage_eq_integral_add (f := F) (c := 0) (R := r) (-Real.pi)
  rw [intervalIntegral.integral_comp_add_right (fun θ => F (circleMap 0 r θ)), zero_add,
    show 2 * Real.pi + -Real.pi = Real.pi by ring] at hPeriod
  rw [hPeriod] at hM
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hA := congrArg (fun z : ℂ => (2 * Real.pi) • z) hM
  rw [smul_smul, mul_inv_cancel₀ hπ.ne', one_smul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hA
  refine (setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_).trans hA
  simp [circleMap, Complex.exp_mul_I, mul_add]

private theorem planar_mean_center_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    let m := ((volume : Measure ℝ) (Ioo (1 / 2) 1)) *
      (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.pi))
    m * ‖F 0‖ₑ ≤ ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ := by
  let S := Ioo (1 / 2 : ℝ) 1
  let T := Ioo (-Real.pi) Real.pi
  let f := (ball (0 : ℂ) 1).indicator (fun z : ℂ => ‖F z‖ₑ)
  let u := ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.pi) * ‖F 0‖ₑ
  have hG : Continuous (fun t : ℝ × ℝ => Complex.polarCoord.symm t) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hA (r : ℝ) (hr : r ∈ S) :
      u ≤ ∫⁻ θ in T, ENNReal.ofReal r * ‖F (Complex.polarCoord.symm (r, θ))‖ₑ := by
    have hUpper :
        ENNReal.ofReal (2 * Real.pi) * ‖F 0‖ₑ ≤
          ∫⁻ θ in T, ‖F (Complex.polarCoord.symm (r, θ))‖ₑ := by
      have h := enorm_integral_le_lintegral_enorm
        (μ := (volume : Measure ℝ).restrict T) (fun θ => F (Complex.polarCoord.symm (r, θ)))
      rw [angular_integral_eq hF, enorm_smul, Real.enorm_eq_ofReal (by positivity)] at h
      exact h
    have hMeas : Measurable (fun θ => ‖F (Complex.polarCoord.symm (r, θ))‖ₑ) :=
      (hF.continuous.comp (hG.comp (continuous_const.prodMk continuous_id))).measurable.enorm
    rw [lintegral_const_mul _ hMeas]
    unfold u
    rw [mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr.1.le) hUpper
  have hS : S ×ˢ T ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact fun _ p => ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans p.1.1, p.2⟩
  have hm : Measurable (fun t : ℝ × ℝ =>
      ENNReal.ofReal t.1 * ‖F (Complex.polarCoord.symm t)‖ₑ) :=
    measurable_fst.ennreal_ofReal.mul ((hF.continuous.comp hG).measurable.enorm)
  have hE : (∫⁻ t in S ×ˢ T, ENNReal.ofReal t.1 * ‖F (Complex.polarCoord.symm t)‖ₑ) =
      ∫⁻ t in S ×ˢ T, ENNReal.ofReal t.1 * f (Complex.polarCoord.symm t) := by
    apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro t ht
    have ht' : Complex.polarCoord.symm t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_polarCoord_symm,
        abs_of_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans ht.1.1)]
      exact ht.1.2
    dsimp only [f]
    rw [indicator_of_mem ht']
  change ((volume : Measure ℝ) S * (ENNReal.ofReal (1 / 2) *
    ENNReal.ofReal (2 * Real.pi))) * ‖F 0‖ₑ ≤ _
  calc
    _ = ∫⁻ _ in S, u := by rw [setLIntegral_const]; dsimp only [u]; ring
    _ ≤ ∫⁻ r in S, ∫⁻ θ in T, ENNReal.ofReal r * ‖F (Complex.polarCoord.symm (r, θ))‖ₑ :=
      setLIntegral_mono
        (by simpa only [Function.uncurry_apply_pair] using
          (hm.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict T))) hA
    _ = ∫⁻ t in S ×ˢ T, ENNReal.ofReal t.1 * ‖F (Complex.polarCoord.symm t)‖ₑ :=
      (setLIntegral_prod _ hm.aemeasurable).symm
    _ ≤ ∫⁻ t in Complex.polarCoord.target, ENNReal.ofReal t.1 * f (Complex.polarCoord.symm t) :=
      hE.trans_le (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl)
    _ = _ := by
      change _ = ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ
      rw [← lintegral_indicator measurableSet_ball]
      exact Complex.lintegral_comp_polarCoord_symm f

/-- An entire function at the center of any unit disk is controlled by
its local planar integral with the same fixed positive factor. -/
theorem exists_planar_entire_mean_factor :
    ∃ m : ℝ≥0∞, 0 < m ∧ m < ∞ ∧ ∀ (F : ℂ → ℂ), Differentiable ℂ F → ∀ p : ℂ,
      m * ‖F p‖ₑ ≤ ∫⁻ z in ball p 1, ‖F z‖ₑ := by
  let S := Ioo (1 / 2 : ℝ) 1
  let m := ((volume : Measure ℝ) S) *
    (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.pi))
  have hS : (0 : ℝ≥0∞) < (volume : Measure ℝ) S := by
    dsimp only [S]
    rw [Real.volume_Ioo]
    norm_num
  have hS' : (volume : Measure ℝ) S < ∞ := by
    dsimp only [S]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine ⟨m, by dsimp only [m]; positivity, ?_, ?_⟩
  · exact ENNReal.mul_lt_top hS' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  intro F hF p
  let G (z : ℂ) := F (z + p)
  have hG : Differentiable ℂ G := hF.comp (differentiable_id.add_const p)
  have h := planar_mean_center_bound hG
  have hB : (∫⁻ z in ball (0 : ℂ) 1, ‖G z‖ₑ) = ∫⁻ z in ball p 1, ‖F z‖ₑ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    let g := (ball p 1).indicator (fun z : ℂ => ‖F z‖ₑ)
    have hg : Measurable g := hF.continuous.measurable.enorm.indicator measurableSet_ball
    apply Eq.trans _ ((measurePreserving_add_right (volume : Measure ℂ) p).lintegral_comp hg)
    apply lintegral_congr
    intro z
    have hz : z ∈ ball (0 : ℂ) 1 ↔ z + p ∈ ball p 1 := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_eq_norm, add_sub_cancel_right]
    dsimp only [g]
    by_cases h0 : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem h0, indicator_of_mem (hz.mp h0)]
    · rw [indicator_of_notMem h0, indicator_of_notMem (mt hz.mpr h0)]
  simpa only [G, zero_add, hB] using h

end WP.Analysis.PainleveCauchyActual
