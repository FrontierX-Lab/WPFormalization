import Papers.WP.Proof.Geometry.HyperbolicPeriodicCrossing

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial Classification

/-- A real SL matrix carrying the imaginary axis to itself either preserves
its two ideal endpoints or is elliptic of trace zero. The latter is excluded
by the actual trace bound, without an assumed orientation of its action. -/
theorem offDiagonal_zero_of_diameter (A : SL(2, ℝ))
    (htrace : 2 ≤ |Matrix.trace A.val|)
    (hdiam : ∀ t : unitInterval, (axisCurve A t).im = 0) :
    A 0 1 = 0 ∧ A 1 0 = 0 := by
  have hbd : A 0 1 * A 1 1 = 0 := by
    have h := hdiam 0
    rw [axisCurve_zero_im] at h
    have hn : -2 * (A 0 1 * A 1 1) = 0 := (div_eq_zero_iff.mp h).elim id
      (fun hden => by
        have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 0)
        have hd' : 0 < A 0 1 ^ 2 + A 1 1 ^ 2 := by
          simpa [axisDenominator, Complex.normSq_apply, pow_two] using hd
        exact (hd'.ne' hden).elim)
    nlinarith
  have hac : A 0 0 * A 1 0 = 0 := by
    have h := hdiam 1
    rw [axisCurve_one_im] at h
    have hn : -2 * (A 0 0 * A 1 0) = 0 := (div_eq_zero_iff.mp h).elim id
      (fun hden => by
        have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 1)
        have hd' : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
          simpa [axisDenominator, Complex.normSq_apply, pow_two, add_comm] using hd
        exact (hd'.ne' hden).elim)
    nlinarith
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  by_cases hc : A 1 0 = 0
  · have hd : A 1 1 ≠ 0 := by intro hd; rw [hc, hd] at hdet; norm_num at hdet
    exact ⟨(mul_eq_zero.mp hbd).resolve_right hd, hc⟩
  · have ha : A 0 0 = 0 := (mul_eq_zero.mp hac).resolve_right hc
    have hb : A 0 1 ≠ 0 := by intro hb; rw [ha, hb] at hdet; norm_num at hdet
    have hd : A 1 1 = 0 := (mul_eq_zero.mp hbd).resolve_left hb
    have htr : Matrix.trace A.val = 0 := by
      simp only [Matrix.trace_fin_two, ha, hd, add_zero]
    rw [htr, abs_zero] at htrace
    norm_num at htrace

/-- Every diagonal real SL action translates the genuine unit-speed
imaginary axis by logarithm of its positive dilation, including central
negative diagonal entries. -/
theorem smul_axis_of_offDiagonal_zero (A : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) (t : ℝ) :
    A • axis t = axis (t + Real.log (A 0 0 ^ 2)) := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    have h := A.property
    simpa only [Matrix.det_fin_two, hb, zero_mul, sub_zero] using h
  have ha : A 0 0 ≠ 0 := by intro ha; rw [ha, zero_mul] at hdet; exact zero_ne_one hdet
  have hd : A 1 1 ≠ 0 := by intro hd; rw [hd, mul_zero] at hdet; exact zero_ne_one hdet
  have hdC : (A 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, hb, hc, Complex.ofReal_zero, zero_mul,
    add_zero, zero_add]
  apply (div_eq_iff hdC).mpr
  apply Complex.ext
  · simp [axis]
  · simp only [axis, UpperHalfPlane.coe_mk, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, mul_zero,
      zero_add, Real.exp_add, Real.exp_log (sq_pos_of_ne_zero ha)]
    linear_combination -(A 0 0 * Real.exp t) * hdet

/-- The coincident-axis alternative is an actual translation when the
matrix has the trace bound satisfied by every element of a free surface
presentation. -/
theorem exists_shift_of_diameter (A : SL(2, ℝ))
    (htrace : 2 ≤ |Matrix.trace A.val|)
    (hdiam : ∀ t : unitInterval, (axisCurve A t).im = 0) :
    ∃ r : ℝ, ∀ t : ℝ, A • axis t = axis (t + r) := by
  obtain ⟨hb, hc⟩ := offDiagonal_zero_of_diameter A htrace hdiam
  exact ⟨Real.log (A 0 0 ^ 2), smul_axis_of_offDiagonal_zero A hb hc⟩

end WP.Geometry.HyperbolicBoundary
