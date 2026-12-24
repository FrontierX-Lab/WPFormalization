import Papers.WP.Proof.Geometry.SemiIdealAngles
import Papers.WP.Proof.Geometry.AxisMatrixIntersection

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicGaussBonnet
open HyperbolicModel.Axial HyperbolicCollar

theorem specialLinear_smul_re (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).re =
      ((A 0 0 * z.re + A 0 1) * (A 1 0 * z.re + A 1 1) +
          A 0 0 * A 1 0 * z.im ^ 2) /
        ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  change (↑(A • z) : ℂ).re = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Complex.div_re, Complex.normSq_apply]
  ring

/-- Pulling back by the actual endpoint frame identifies its full axis with
exactly the Euclidean semicircle orthogonal to the boundary. -/
theorem endpointFrame_inv_re_eq_zero_iff (x y : ℝ) (hxy : x < y) (z : ℍ) :
    ((endpointFrame x y hxy)⁻¹ • z).re = 0 ↔
      (z.re - x) * (z.re - y) + z.im ^ 2 = 0 := by
  rw [specialLinear_smul_re]
  rw [endpointFrame_inv_val]
  change ((1 * z.re + -x) * (-(1 / (y - x)) * z.re + y / (y - x)) +
    1 * -(1 / (y - x)) * z.im ^ 2) /
    ((-(1 / (y - x)) * z.re + y / (y - x)) ^ 2 +
    (-(1 / (y - x)) * z.im) ^ 2) = 0 ↔ _
  simp only [one_mul]
  have hg : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have hv : -(1 / (y - x)) * z.im ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hg)) z.im_pos.ne'
  have hd : (-(1 / (y - x)) * z.re + y / (y - x)) ^ 2 +
      (-(1 / (y - x)) * z.im) ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv))
  rw [div_eq_zero_iff, or_iff_left hd]
  constructor <;> intro h
  · field_simp [hg] at h
    nlinarith only [h]
  · field_simp [hg]
    nlinarith only [h]

theorem range_endpointFrame_axis (x y : ℝ) (hxy : x < y) :
    range (conjugateAxis (endpointFrame x y hxy)) =
      {z : ℍ | (z.re - x) * (z.re - y) + z.im ^ 2 = 0} := by
  ext z
  change z ∈ range (conjugateAxis (endpointFrame x y hxy)) ↔
    (z.re - x) * (z.re - y) + z.im ^ 2 = 0
  rw [← endpointFrame_inv_re_eq_zero_iff x y hxy z, ← mem_range_axis_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [conjugateAxis]⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa [conjugateAxis] using congrArg (fun w : ℍ => endpointFrame x y hxy • w) ht

/-- Every real-centered semicircle in the upper half-plane is the image of
a genuine isometric line for the original Poincare metric. -/
theorem semicircle_isometric_line (c R : ℝ) (hR : 0 < R) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧
      range γ = {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} := by
  let A := endpointFrame (c - R) (c + R) (by linarith)
  refine ⟨conjugateAxis A, isometry_conjugateAxis A, ?_⟩
  rw [range_endpointFrame_axis]
  ext z
  simp only [mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith only [h]

/-- The other two sides of the triangle are actual isometric vertical lines. -/
theorem vertical_isometric_line (x : ℝ) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ range γ = {z : ℍ | z.re = x} := by
  refine ⟨fun t => ⟨⟨x, Real.exp t⟩, Real.exp_pos t⟩,
    UpperHalfPlane.isometry_vertical_line x, ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    refine ⟨Real.log z.im, ?_⟩
    apply UpperHalfPlane.ext_re_im
    · exact hz.symm
    · exact Real.exp_log z.im_pos

end WP.Geometry.HyperbolicGaussBonnet
