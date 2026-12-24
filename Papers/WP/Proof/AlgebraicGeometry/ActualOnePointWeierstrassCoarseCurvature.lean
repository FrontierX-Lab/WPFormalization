import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoefficientCurvatureReadout
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The coarse orbits of the original nonzero short coefficients and their chartwise curvature. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open WP.Geometry.FubiniStudy
open scoped ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem exists_complex_unit_pow_eq (z : ℂ) (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ u : ℂˣ, (u : ℂ) ^ n = z := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  have hx₀ : x ≠ 0 := by
    intro h
    apply hz
    rw [← hx, h, zero_pow (Nat.ne_of_gt hn)]
  exact ⟨Units.mk0 x hx₀, hx⟩

/-- Equality in the original coarse coordinate is exactly the original weighted rescaling. -/
theorem markedShortCoarseReadout_eq_iff_rescale {A B C D : ℂ}
    (hAB : A ≠ 0 ∨ B ≠ 0) (hCD : C ≠ 0 ∨ D ≠ 0) :
    markedShortCoarseReadout A B = markedShortCoarseReadout C D ↔
      ∃ u : ℂˣ, (u : ℂ) ^ 4 * A = C ∧ (u : ℂ) ^ 6 * B = D := by
  constructor
  · intro h
    by_cases hA : A = 0
    · have hC : C = 0 := by
        by_contra hC
        simp [markedShortCoarseReadout, hA, hC] at h
      have hB : B ≠ 0 := hAB.resolve_left fun hn => hn hA
      have hD : D ≠ 0 := hCD.resolve_left fun hn => hn hC
      obtain ⟨u, hu⟩ := exists_complex_unit_pow_eq (D / B)
        (div_ne_zero hD hB) (by decide : 0 < 6)
      exact ⟨u, by simp [hA, hC], by rw [hu, div_mul_cancel₀ D hB]⟩
    · have hC : C ≠ 0 := by
        intro hC
        simp [markedShortCoarseReadout, hA, hC] at h
      have hRatio : B ^ 2 / A ^ 3 = D ^ 2 / C ^ 3 := by
        simpa [markedShortCoarseReadout, hA, hC] using h
      have hCross := (div_eq_div_iff (pow_ne_zero 3 hA) (pow_ne_zero 3 hC)).mp hRatio
      by_cases hB : B = 0
      · have hD : D = 0 := by
          by_contra hD
          apply mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 3 hA)
          simpa [hB] using hCross.symm
        obtain ⟨u, hu⟩ := exists_complex_unit_pow_eq (C / A)
          (div_ne_zero hC hA) (by decide : 0 < 4)
        exact ⟨u, by rw [hu, div_mul_cancel₀ C hA], by simp [hB, hD]⟩
      · have hD : D ≠ 0 := by
          intro hD
          apply mul_ne_zero (pow_ne_zero 2 hB) (pow_ne_zero 3 hC)
          simpa [hD] using hCross
        let a := C / A
        let b := D / B
        have ha : a ≠ 0 := div_ne_zero hC hA
        have hb : b ≠ 0 := div_ne_zero hD hB
        have hRelation : b ^ 2 = a ^ 3 := by
          dsimp [a, b]
          rw [div_pow, div_pow]
          apply (div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 3 hA)).2
          simpa only [mul_comm (C ^ 3) (B ^ 2)] using hCross.symm
        obtain ⟨u, hu⟩ := exists_complex_unit_pow_eq (b / a) (div_ne_zero hb ha) (by decide : 0 < 2)
        have hSquare : (b / a) ^ 2 = a := by
          rw [div_pow, hRelation]
          exact (div_eq_iff (pow_ne_zero 2 ha)).2 (by ring)
        have hCube : (b / a) ^ 3 = b := by
          calc
            _ = (b / a) ^ 2 * (b / a) := by ring
            _ = a * (b / a) := by rw [hSquare]
            _ = b := by
              rw [← mul_div_assoc]
              exact (div_eq_iff ha).2 (mul_comm _ _)
        refine ⟨u, ?_, ?_⟩
        · calc
            _ = ((u : ℂ) ^ 2) ^ 2 * A := by ring
            _ = C := by
              rw [hu, hSquare]
              exact div_mul_cancel₀ C hA
        · calc
            _ = ((u : ℂ) ^ 2) ^ 3 * B := by ring
            _ = D := by
              rw [hu, hCube]
              exact div_mul_cancel₀ D hB
  · rintro ⟨u, rfl, rfl⟩
    exact (markedShortCoarseReadout_rescale A B u).symm

/-- Both coordinate charts come from genuine nonzero short coefficients. -/
theorem exists_markedShortCoarseReadout (z : OnePoint ℂ) :
    ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ markedShortCoarseReadout A B = z := by
  cases z with
  | infty => exact ⟨0, 1, Or.inr one_ne_zero, by simp [markedShortCoarseReadout]⟩
  | coe x =>
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
    exact ⟨1, b, Or.inl one_ne_zero, by rw [markedShortCoarseReadout_fourthChart, hb]⟩

private theorem range_onePointReciprocalChart :
    Set.range onePointReciprocalChart = ({OnePoint.some (0 : ℂ)} : Set (OnePoint ℂ))ᶜ := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hw : w = 0
    · simp [onePointReciprocalChart, hw]
    · simp [onePointReciprocalChart, hw]
  · intro hz
    cases z with
    | infty => exact ⟨0, by simp [onePointReciprocalChart]⟩
    | coe w =>
      have hw : w ≠ 0 := by simpa using hz
      exact ⟨w⁻¹, by simp [onePointReciprocalChart, hw]⟩

private theorem restrict_compl_singleton_of_zero (μ : Measure (OnePoint ℂ)) (z : OnePoint ℂ)
    (hz : μ {z} = 0) : μ.restrict ({z} : Set (OnePoint ℂ))ᶜ = μ := by
  simpa only [Measure.restrict_eq_zero.mpr hz, add_zero] using
    Measure.restrict_compl_add_restrict (μ := μ) (measurableSet_singleton z)

/-- Glue the two actual weighted pushforwards on a disjoint cover of the coarse coordinate. -/
def markedCoefficientCurvatureMeasure : Measure (OnePoint ℂ) :=
  fourthChartCurvatureOnProjectiveLine.restrict (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) +
    sixthChartCurvatureOnProjectiveLine.restrict (Set.range (OnePoint.some : ℂ → OnePoint ℂ))ᶜ

theorem markedCoefficientCurvatureMeasure_eq_fourth :
    markedCoefficientCurvatureMeasure = fourthChartCurvatureOnProjectiveLine := by
  rw [markedCoefficientCurvatureMeasure, ← normalizedCotangentChartCurvatures_agree]
  apply Measure.restrict_add_restrict_compl
  rw [← OnePoint.compl_infty]
  exact (measurableSet_singleton (OnePoint.infty : OnePoint ℂ)).compl

/-- The glued measure recovers the original weighted curvature in both coefficient charts. -/
theorem markedCoefficientCurvatureMeasure_chart_restrictions :
    (markedCoefficientCurvatureMeasure.restrict (Set.range (OnePoint.some : ℂ → OnePoint ℂ)) =
      fourthChartCurvatureOnProjectiveLine) ∧
    (markedCoefficientCurvatureMeasure.restrict (Set.range onePointReciprocalChart) =
      sixthChartCurvatureOnProjectiveLine) := by
  constructor
  · rw [markedCoefficientCurvatureMeasure_eq_fourth, ← OnePoint.compl_infty]
    exact restrict_compl_singleton_of_zero _ _ fourthChartCurvatureOnProjectiveLine_infinity
  · rw [markedCoefficientCurvatureMeasure_eq_fourth, normalizedCotangentChartCurvatures_agree,
      range_onePointReciprocalChart]
    apply restrict_compl_singleton_of_zero
    rw [sixthChartCurvatureOnProjectiveLine_eq, Measure.smul_apply, smul_eq_mul,
      projectiveFSMeasure_finite_singleton, mul_zero]

/-- The resulting real-weighted curvature integral is the genus-one one-marked coefficient value. -/
theorem markedCoefficientCurvatureMeasure_total :
    (markedCoefficientCurvatureMeasure Set.univ).toReal = 1 / 24 :=
  originalMarkedCurvatureTotal_of_coefficient_chart_restrictions _
    markedCoefficientCurvatureMeasure_chart_restrictions.1
    markedCoefficientCurvatureMeasure_chart_restrictions.2

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
