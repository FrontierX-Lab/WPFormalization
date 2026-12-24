import Math.Geometry.HyperbolicCayley
import Papers.WP.Proof.Geometry.HyperbolicAxis

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Complex Set

namespace WP.Geometry.HyperbolicBoundary

/-- Numerator of the actual Cayley image of A·i(t/(1-t)), after clearing
only the real parameter denominator. -/
def axisNumerator (A : SL(2, ℝ)) (t : ℝ) : ℂ :=
  ⟨A 0 1 * (1 - t) + A 1 0 * t, A 0 0 * t - A 1 1 * (1 - t)⟩

/-- Denominator of the same actual fractional-linear expression. -/
def axisDenominator (A : SL(2, ℝ)) (t : ℝ) : ℂ :=
  ⟨A 0 1 * (1 - t) - A 1 0 * t, A 0 0 * t + A 1 1 * (1 - t)⟩

theorem axis_norm_gap (A : SL(2, ℝ)) (t : ℝ) :
    Complex.normSq (axisDenominator A t) - Complex.normSq (axisNumerator A t) =
      4 * t * (1 - t) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  calc
    _ = 4 * t * (1 - t) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      simp only [Complex.normSq_apply, axisDenominator, axisNumerator]
      ring
    _ = _ := by rw [hd, mul_one]

theorem axisDenominator_ne_zero (A : SL(2, ℝ)) (t : unitInterval) :
    axisDenominator A t ≠ 0 := by
  intro he
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  by_cases ht0 : (t : ℝ) = 0
  · simp only [axisDenominator, ht0, sub_zero, mul_one, mul_zero,
      zero_add, Complex.zero_re, Complex.zero_im] at hr hi
    rw [hr, hi] at hd
    norm_num at hd
  · by_cases ht1 : (t : ℝ) = 1
    · simp only [axisDenominator, ht1, sub_self, mul_one, mul_zero,
        zero_sub, add_zero, Complex.zero_re, Complex.zero_im] at hr hi
      have hc : A 1 0 = 0 := neg_eq_zero.mp hr
      rw [hi, hc] at hd
      norm_num at hd
    · have hgap := axis_norm_gap A t
      rw [he, Complex.normSq_zero, zero_sub] at hgap
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
      have : 0 < 4 * (t : ℝ) * (1 - t) := by positivity
      nlinarith only [hgap, Complex.normSq_nonneg (axisNumerator A t), this]

/-- The literal rational compactification of every actual SL translate of the
vertical hyperbolic axis, including both endpoints on the unit circle. -/
def axisCurve (A : SL(2, ℝ)) (t : unitInterval) : ℂ :=
  axisNumerator A t / axisDenominator A t

theorem axisCurve_norm_le_one (A : SL(2, ℝ)) (t : unitInterval) : ‖axisCurve A t‖ ≤ 1 := by
  rw [axisCurve, norm_div, div_le_one (norm_pos_iff.mpr (axisDenominator_ne_zero A t))]
  have hgap := axis_norm_gap A t
  have hnonneg : 0 ≤ 4 * (t : ℝ) * (1 - t) :=
    mul_nonneg (mul_nonneg (by norm_num) t.property.1) (sub_nonneg.mpr t.property.2)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hgap
  nlinarith only [hgap, hnonneg, norm_nonneg (axisDenominator A t),
    norm_nonneg (axisNumerator A t)]

theorem axisCurve_norm_lt_one (A : SL(2, ℝ)) (t : unitInterval)
    (ht : t ∈ Ioo (0 : unitInterval) 1) : ‖axisCurve A t‖ < 1 := by
  rw [axisCurve, norm_div, div_lt_one (norm_pos_iff.mpr (axisDenominator_ne_zero A t))]
  have hgap := axis_norm_gap A t
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hpos : 0 < 4 * (t : ℝ) * (1 - t) := by positivity
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hgap
  nlinarith only [hgap, hpos, norm_nonneg (axisDenominator A t),
    norm_nonneg (axisNumerator A t)]

theorem continuous_axisCurve (A : SL(2, ℝ)) : Continuous (axisCurve A) := by
  have hn : Continuous (fun t : unitInterval => axisNumerator A t) := by
    unfold axisNumerator
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : unitInterval =>
        (A 0 1 * (1 - (t : ℝ)) + A 1 0 * t, A 0 0 * t - A 1 1 * (1 - t))) by fun_prop)
  have hd : Continuous (fun t : unitInterval => axisDenominator A t) := by
    unfold axisDenominator
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : unitInterval =>
        (A 0 1 * (1 - (t : ℝ)) - A 1 0 * t, A 0 0 * t + A 1 1 * (1 - t))) by fun_prop)
  exact hn.div hd (axisDenominator_ne_zero A)

theorem axis_cross_real (A : SL(2, ℝ)) (s t : ℝ) :
    (axisNumerator A s * axisDenominator A t -
      axisNumerator A t * axisDenominator A s).re = 2 * (t - s) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  calc
    _ = 2 * (t - s) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
      simp only [Complex.sub_re, Complex.mul_re, axisNumerator, axisDenominator]
      ring
    _ = _ := by rw [hd, mul_one]

theorem axisCurve_injective (A : SL(2, ℝ)) : Function.Injective (axisCurve A) := by
  intro s t he
  have hx := (div_eq_div_iff (axisDenominator_ne_zero A s) (axisDenominator_ne_zero A t)).mp he
  have hr := axis_cross_real A s t
  rw [hx, sub_self, Complex.zero_re] at hr
  apply Subtype.ext
  linarith only [hr]

def compactifiedAxis (A : SL(2, ℝ)) : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun t => ⟨axisCurve A t, by simpa only [Metric.mem_closedBall, dist_zero_right]
    using axisCurve_norm_le_one A t⟩, (continuous_axisCurve A).subtype_mk (fun t =>
      by simpa only [Metric.mem_closedBall, dist_zero_right] using axisCurve_norm_le_one A t)⟩

end WP.Geometry.HyperbolicBoundary
