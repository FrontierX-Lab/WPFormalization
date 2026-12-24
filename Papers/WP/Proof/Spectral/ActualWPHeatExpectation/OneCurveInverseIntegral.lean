import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The genuine one-curve Mirzakhani source integral of inverse physical
length is finite: the original length Jacobian cancels the inverse. This is
fixed-type integrability, without a cusp-density or genus asymptotic bound. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP WP.External

open Classical in
def inverseOneCurveTest (R : ℝ) (x : Fin 1 → ℝ) : ℝ≥0∞ :=
  if 0 < x 0 ∧ x 0 ≤ R then ENNReal.ofReal (1 / x 0) else 0

theorem inverseOneCurveTest_measurable (R : ℝ) : Measurable (inverseOneCurveTest R) := by
  unfold inverseOneCurveTest
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const))
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_pi_apply 0)))
    measurable_const

theorem one_curve_inverse_length_kernel_finite {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) {n : ℕ} (D : MulticurveCutData n 1)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (R : ℝ) :
    (∫⁻ x : Fin 1 → ℝ in {x | ∀ i, 0 ≤ x i},
      inverseOneCurveTest R x * ENNReal.ofReal (D.volumeProduct G x) *
        ∏ i, ENNReal.ofReal (x i)) ≠ ⊤ := by
  classical
  obtain ⟨C, hC, hbound⟩ := fixed_cut_volume_compact_bound G D hs R
  let box := Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ => R)
  have hbox : MeasurableSet box := isClosed_Icc.measurableSet
  have hpoint (x : Fin 1 → ℝ) :
      inverseOneCurveTest R x * ENNReal.ofReal (D.volumeProduct G x) *
        ∏ i, ENNReal.ofReal (x i) ≤ box.indicator (fun _ => ENNReal.ofReal C) x := by
    by_cases hx : 0 < x 0 ∧ x 0 ≤ R
    · have hxall : ∀ i : Fin 1, x i ∈ Icc (0 : ℝ) R := by
        intro i; rw [Fin.eq_zero i]; exact ⟨hx.1.le, hx.2⟩
      have hmem : x ∈ box := ⟨fun i => (hxall i).1, fun i => (hxall i).2⟩
      have hcancel : ENNReal.ofReal (1 / x 0) * ENNReal.ofReal (x 0) = 1 := by
        rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hx.1.le),
          one_div_mul_cancel hx.1.ne', ENNReal.ofReal_one]
      simp only [inverseOneCurveTest, ite_eq_left hx, Fin.prod_univ_one,
        indicator_of_mem hmem]
      calc
        _ = ENNReal.ofReal (D.volumeProduct G x) *
            (ENNReal.ofReal (1 / x 0) * ENNReal.ofReal (x 0)) := by ac_rfl
        _ = ENNReal.ofReal (D.volumeProduct G x) := by rw [hcancel, mul_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound x hxall)
    · simp only [inverseOneCurveTest, ite_eq_right hx, zero_mul]
      exact zero_le
  have hmajor : (∫⁻ x : Fin 1 → ℝ, box.indicator (fun _ => ENNReal.ofReal C) x) ≠ ⊤ := by
    rw [lintegral_indicator_const hbox]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (IsCompact.measure_lt_top isCompact_Icc).ne
  exact ne_top_of_le_ne_top hmajor (lintegral_mono' Measure.restrict_le_self hpoint)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
theorem one_curve_inverse_orbit_integral_finite {g n : ℕ} (hst : Stable g n)
    (hex1 : (g, n) ≠ (1, 1)) (hex2 : (g, n) ≠ (2, 0))
    (o : T.Orbit g n 1) (R : ℝ) :
    (∫⁻ X, T.orbitSum o (inverseOneCurveTest R) X ∂G.wpMeasure g n (fun _ => 0)) ≠ ⊤ := by
  rw [MI.orbit_integral o hst hex1 hex2 _ (inverseOneCurveTest_measurable R)]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by
      exact_mod_cast (Nat.ne_of_gt (T.cut o).orientationStabilizerIndex_pos))
  · exact one_curve_inverse_length_kernel_finite G (T.cut o) (T.cut_stable o) R

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
