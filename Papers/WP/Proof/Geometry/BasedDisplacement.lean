import Papers.WP.Proof.Geometry.SmallDisplacementAlgebra

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

/-- The actual Möbius image of `i` in real coordinates. -/
theorem smul_I_coordinates (A : SL(2, ℝ)) :
    (A • UpperHalfPlane.I).re = (A 0 0 * A 1 0 + A 0 1 * A 1 1) /
      ((A 1 0)^2 + (A 1 1)^2) ∧
    (A • UpperHalfPlane.I).im = 1 / ((A 1 0)^2 + (A 1 1)^2) := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply A UpperHalfPlane.I
  constructor
  · have h := congrArg Complex.re hcoe
    simpa [Complex.div_re, Complex.normSq_apply, Algebra.algebraMap_self_apply,
      pow_two, add_div, add_comm, mul_comm, mul_left_comm] using h
  · have h := congrArg Complex.im hcoe
    simp only [UpperHalfPlane.coe_im] at h
    rw [h]
    simp [Complex.div_im, Complex.normSq_apply, pow_two, ← sub_div, hd, add_comm]

/-- Exact displacement formula for the original upper-half-plane metric,
not an assigned matrix size masquerading as hyperbolic distance. -/
theorem cosh_dist_I_smul (A : SL(2, ℝ)) :
    Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) = 1 + 2 * symmetricSize A := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hpos : 0 < (A 1 0)^2 + (A 1 1)^2 := by
    by_contra h
    have hc : A 1 0 = 0 := by nlinarith [sq_nonneg (A 1 1)]
    have hd' : A 1 1 = 0 := by nlinarith [sq_nonneg (A 1 0)]
    rw [hc, hd'] at hd
    norm_num at hd
  obtain ⟨hre, him⟩ := smul_I_coordinates A
  rw [UpperHalfPlane.cosh_dist', hre, him]
  norm_num [UpperHalfPlane.I_re, UpperHalfPlane.I_im, symmetricSize]
  field_simp [hpos.ne']
  nlinarith [sq_nonneg (A 0 0 * A 1 1 - A 0 1 * A 1 0 - 1),
    congrArg (fun x : ℝ => x^2) hd]

/-- Original displacement below one half implies the explicit certified
smallness used in the trace and contraction estimates. -/
theorem symmetricSize_lt_of_displacement (A : SL(2, ℝ))
    (hA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2) :
    symmetricSize A < 1/15 := by
  have hc : Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) <
      Real.cosh (1/2 : ℝ) :=
    Real.cosh_strictMonoOn dist_nonneg (by norm_num) hA
  rw [cosh_dist_I_smul] at hc
  linarith [cosh_half_lt]

/-- A based trace defect bound, with the original half-unit hypotheses. -/
theorem trace_defect_lt_of_displacement (A B : SL(2, ℝ))
    (hA : 2 ≤ |Matrix.trace A.val|) (hB : 2 ≤ |Matrix.trace B.val|)
    (hdA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2)
    (hdB : dist UpperHalfPlane.I (B • UpperHalfPlane.I) < 1/2) :
    |Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2| < 16/225 := by
  have ha := symmetricSize_lt_of_displacement A hdA
  have hb := symmetricSize_lt_of_displacement B hdB
  have hbound := trace_commutator_bound A B hA hB
  have hsa := symmetricSize_nonneg A
  have hmul : symmetricSize A * symmetricSize B < (1/15 : ℝ) * (1/15 : ℝ) :=
    (mul_le_mul_of_nonneg_left hb.le hsa).trans_lt
      (mul_lt_mul_of_pos_right ha (by norm_num))
  linarith

end WP.Geometry.HyperbolicMargulis
