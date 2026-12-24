import Papers.WP.Proof.Geometry.HyperbolicCayleyAxis

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Complex Set

namespace WP.Geometry.HyperbolicBoundary

/-- Endpoint norms are exactly one; the compactification does not terminate
at two extra interior points. -/
theorem axisCurve_norm_eq_one_of_endpoint (A : SL(2, ℝ)) (t : unitInterval)
    (ht : t = 0 ∨ t = 1) : ‖axisCurve A t‖ = 1 := by
  have hz : 4 * (t : ℝ) * (1 - t) = 0 := by
    rcases ht with rfl | rfl <;> norm_num
  have hgap := axis_norm_gap A t
  rw [hz, sub_eq_zero] at hgap
  have he : ‖axisNumerator A t‖ = ‖axisDenominator A t‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hgap
    nlinarith only [hgap, norm_nonneg (axisNumerator A t), norm_nonneg (axisDenominator A t)]
  rw [axisCurve, norm_div, he, div_self (norm_ne_zero_iff.mpr (axisDenominator_ne_zero A t))]

theorem axisCurve_endpoints_distinct (A : SL(2, ℝ)) : axisCurve A 0 ≠ axisCurve A 1 := by
  intro h
  have he := axisCurve_injective A h
  exact zero_ne_one he

theorem compactifiedAxis_injective (A : SL(2, ℝ)) : Function.Injective (compactifiedAxis A) := by
  intro s t h
  exact axisCurve_injective A (congrArg Subtype.val h)

theorem axisCurve_zero_im (A : SL(2, ℝ)) :
    (axisCurve A 0).im = -2 * (A 0 1 * A 1 1) / (A 0 1 ^ 2 + A 1 1 ^ 2) := by
  simp only [axisCurve, Complex.div_im, axisNumerator, axisDenominator,
    Complex.normSq_apply, show ((0 : unitInterval) : ℝ) = 0 from rfl]
  ring

theorem axisCurve_one_im (A : SL(2, ℝ)) :
    (axisCurve A 1).im = -2 * (A 0 0 * A 1 0) / (A 0 0 ^ 2 + A 1 0 ^ 2) := by
  simp only [axisCurve, Complex.div_im, axisNumerator, axisDenominator,
    Complex.normSq_apply, show ((1 : unitInterval) : ℝ) = 1 from rfl]
  ring

theorem axisCurve_im (A : SL(2, ℝ)) (t : unitInterval) :
    (axisCurve A t).im =
      -2 * (A 0 0 * A 1 0 * (t : ℝ) ^ 2 + A 0 1 * A 1 1 * (1 - t) ^ 2) /
        Complex.normSq (axisDenominator A t) := by
  simp only [axisCurve, Complex.div_im, axisNumerator, axisDenominator, Complex.normSq_apply]
  ring

/-- If an actual geodesic meets the normalized axis in the open disk, then
its ideal endpoints alternate across that diameter, unless it lies on it. -/
theorem alternate_or_diameter_of_axisCurve_im_zero (A : SL(2, ℝ)) (t : unitInterval)
    (ht : t ∈ Ioo (0 : unitInterval) 1) (hz : (axisCurve A t).im = 0) :
    (axisCurve A 0).im * (axisCurve A 1).im < 0 ∨
      ∀ s : unitInterval, (axisCurve A s).im = 0 := by
  have hn : Complex.normSq (axisDenominator A t) ≠ 0 :=
    (Complex.normSq_pos.mpr (axisDenominator_ne_zero A t)).ne'
  rw [axisCurve_im, div_eq_zero_iff] at hz
  have he : A 0 0 * A 1 0 * (t : ℝ) ^ 2 + A 0 1 * A 1 1 * (1 - t) ^ 2 = 0 := by
    have hnum := hz.resolve_right hn
    nlinarith only [hnum]
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have htsq : 0 < (t : ℝ) ^ 2 := sq_pos_of_pos ht0
  have husq : 0 < (1 - (t : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht1)
  by_cases hac : A 0 0 * A 1 0 = 0
  · have hbd : A 0 1 * A 1 1 = 0 := by
      rw [hac, zero_mul, zero_add] at he
      exact (mul_eq_zero.mp he).resolve_right husq.ne'
    right
    intro s
    rw [axisCurve_im, hac, hbd]
    simp
  · have hprod : (A 0 1 * A 1 1) * (A 0 0 * A 1 0) < 0 := by
      have hmul := congrArg (fun x : ℝ => x * (A 0 0 * A 1 0)) he
      have hpos : 0 < (A 0 0 * A 1 0) ^ 2 * (t : ℝ) ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hac) htsq
      nlinarith only [hmul, hpos, husq]
    left
    rw [axisCurve_zero_im, axisCurve_one_im]
    have hd0 : 0 < A 0 1 ^ 2 + A 1 1 ^ 2 := by
      have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 0)
      simpa [axisDenominator, Complex.normSq_apply, pow_two] using hd
    have hd1 : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
      have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 1)
      simpa [axisDenominator, Complex.normSq_apply, pow_two, add_comm] using hd
    rw [← mul_div_mul_comm]
    apply div_neg_of_neg_of_pos
    · nlinarith only [hprod]
    · exact mul_pos hd0 hd1

end WP.Geometry.HyperbolicBoundary
