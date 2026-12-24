import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The scalar Cauchy kernel is uniformly locally integrable in the spectral plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Complex MeasureTheory Metric Set
open scoped ENNReal

private theorem planar_enorm_eq {z : ℂ} : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
  rw [ofReal_norm]

/-- The area mass of the inverse-distance kernel on a centered disk is finite. -/
theorem lintegral_ball_inverse_enorm_lt_top (R : ℝ) :
    (∫⁻ z in ball (0 : ℂ) R, ‖z‖ₑ⁻¹) < ∞ := by
  let f := (ball (0 : ℂ) R).indicator (fun z : ℂ => ‖z‖ₑ⁻¹)
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ t in Complex.polarCoord.target, ENNReal.ofReal t.1 * f (Complex.polarCoord.symm t)) < ∞
  have hT : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  let D := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have he : (∫⁻ t in Complex.polarCoord.target,
      ENNReal.ofReal t.1 * f (Complex.polarCoord.symm t)) = ∫⁻ _ in D, 1 := by
    rw [← lintegral_indicator hT, ← lintegral_indicator hD]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Complex.polarCoord.target
    · have ht' : 0 < t.1 ∧ -Real.pi < t.2 ∧ t.2 < Real.pi := by
        rwa [Complex.polarCoord_target] at ht
      rw [indicator_of_mem ht]
      have hR : Complex.polarCoord.symm t ∈ ball (0 : ℂ) R ↔ t.1 < R := by
        rw [mem_ball, dist_zero_right, norm_polarCoord_symm, abs_of_pos ht'.1]
      by_cases h : t.1 < R
      · have hDt : t ∈ D := ⟨⟨ht'.1, h⟩, ht'.2⟩
        dsimp only [f]
        rw [indicator_of_mem hDt, indicator_of_mem (hR.mpr h), planar_enorm_eq,
          norm_polarCoord_symm, abs_of_pos ht'.1]
        exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht'.1).ne' ENNReal.ofReal_ne_top
      · have hDt : t ∉ D := fun h' => h h'.1.2
        dsimp only [f]
        rw [indicator_of_notMem hDt, indicator_of_notMem (mt hR.mp h), mul_zero]
    · have hDt : t ∉ D := fun h => ht (by
        rw [Complex.polarCoord_target]
        exact ⟨h.1.1, h.2⟩)
      rw [indicator_of_notMem ht, indicator_of_notMem hDt]
  have hBound : volume D ≠ ∞ := by
    apply ne_of_lt
    refine (measure_mono (t := Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) fun _ h =>
      ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩).trans_lt ?_
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  rw [he, setLIntegral_const, one_mul]
  exact lt_top_iff_ne_top.mpr hBound

private theorem lintegral_ball_inverse_enorm_translate (p : ℂ) (R : ℝ) :
    (∫⁻ z in ball p R, ‖z - p‖ₑ⁻¹) = ∫⁻ z in ball (0 : ℂ) R, ‖z‖ₑ⁻¹ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  let f := (ball (0 : ℂ) R).indicator (fun z : ℂ => ‖z‖ₑ⁻¹)
  have hf : Measurable f := (measurable_enorm.inv).indicator measurableSet_ball
  have hp := (measurePreserving_add_right (volume : Measure ℂ) (-p)).lintegral_comp hf
  refine (lintegral_congr fun z => ?_).trans hp
  have hb : z ∈ ball p R ↔ z + -p ∈ ball (0 : ℂ) R := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_zero_right, sub_eq_add_neg]
  by_cases hz : z ∈ ball p R
  · dsimp only [f]
    rw [indicator_of_mem hz, indicator_of_mem (hb.mp hz), sub_eq_add_neg]
  · dsimp only [f]
    rw [indicator_of_notMem hz, indicator_of_notMem (mt hb.mpr hz)]

/-- The planar local kernel mass on any unit disk is bounded uniformly in both centers. -/
theorem exists_uniform_lintegral_ball_inverse_distance :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p w : ℂ,
      (∫⁻ z in ball p 1, ‖w - z‖ₑ⁻¹) ≤ C := by
  let A := ∫⁻ z in ball (0 : ℂ) 3, ‖z‖ₑ⁻¹
  let B := (volume : Measure ℂ) (ball 0 1)
  refine ⟨A + B, ENNReal.add_lt_top.mpr ⟨lintegral_ball_inverse_enorm_lt_top 3, ?_⟩, ?_⟩
  · exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  intro p w
  by_cases hNear : dist p w < 2
  · have hSub : ball p 1 ⊆ ball w 3 := by
      intro z hz
      exact mem_ball.mpr ((dist_triangle z p w).trans_lt (by linarith only [mem_ball.mp hz, hNear]))
    calc
      _ ≤ ∫⁻ z in ball w 3, ‖w - z‖ₑ⁻¹ := lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
      _ = A := by
        have he (z : ℂ) : ‖w - z‖ₑ = ‖z - w‖ₑ := by simp only [planar_enorm_eq, norm_sub_rev w z]
        simp_rw [he]
        exact lintegral_ball_inverse_enorm_translate w 3
      _ ≤ _ := le_self_add
  · have hB (z : ℂ) (hz : z ∈ ball p 1) : ‖w - z‖ₑ⁻¹ ≤ 1 := by
      have he := dist_triangle p z w
      rw [dist_comm p z, dist_eq_norm z w, norm_sub_rev z w] at he
      have hN : 1 ≤ ‖w - z‖ := by linarith only [he, mem_ball.mp hz, le_of_not_gt hNear]
      have hn : (1 : ℝ≥0∞) ≤ ‖w - z‖ₑ := by
        rw [planar_enorm_eq, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hN
      simpa only [inv_one] using (ENNReal.inv_le_inv.mpr hn)
    calc
      _ ≤ ∫⁻ _ in ball p 1, 1 := setLIntegral_mono measurable_const hB
      _ = B := by
        rw [setLIntegral_const, one_mul]
        have he : (fun z : ℂ => z + -p) ⁻¹' ball (0 : ℂ) 1 = ball p 1 := by
          ext z
          simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
        rw [← he]
        exact (measurePreserving_add_right (volume : Measure ℂ) (-p)).measure_preimage
          (measurableSet_ball (x := (0 : ℂ)) (ε := 1)).nullMeasurableSet
      _ ≤ _ := le_add_self

end WP.Analysis.PainleveCauchyActual
