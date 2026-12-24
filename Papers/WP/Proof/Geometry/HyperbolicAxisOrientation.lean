import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial Classification

/-- For a general change of frame, the coincident diameter may preserve or
exchange its endpoints. No free-group trace bound is imposed on this change
of frame, which need not itself be a deck element. -/
theorem diagonal_or_antidiagonal_of_diameter (A : SL(2, ℝ))
    (hdiam : ∀ t : unitInterval, (axisCurve A t).im = 0) :
    (A 0 1 = 0 ∧ A 1 0 = 0) ∨ (A 0 0 = 0 ∧ A 1 1 = 0) := by
  have hbd : A 0 1 * A 1 1 = 0 := by
    have h := hdiam 0
    rw [axisCurve_zero_im] at h
    have hd : 0 < A 0 1 ^ 2 + A 1 1 ^ 2 := by
      have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 0)
      simpa [axisDenominator, Complex.normSq_apply, pow_two] using hd
    have hn := (div_eq_zero_iff.mp h).resolve_right hd.ne'
    nlinarith only [hn]
  have hac : A 0 0 * A 1 0 = 0 := by
    have h := hdiam 1
    rw [axisCurve_one_im] at h
    have hd : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
      have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero A 1)
      simpa [axisDenominator, Complex.normSq_apply, pow_two, add_comm] using hd
    have hn := (div_eq_zero_iff.mp h).resolve_right hd.ne'
    nlinarith only [hn]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  by_cases hc : A 1 0 = 0
  · have hd : A 1 1 ≠ 0 := by intro hd; rw [hc, hd] at hdet; norm_num at hdet
    exact Or.inl ⟨(mul_eq_zero.mp hbd).resolve_right hd, hc⟩
  · have ha : A 0 0 = 0 := (mul_eq_zero.mp hac).resolve_right hc
    have hb : A 0 1 ≠ 0 := by intro hb; rw [ha, hb] at hdet; norm_num at hdet
    exact Or.inr ⟨ha, (mul_eq_zero.mp hbd).resolve_left hb⟩

/-- The concrete quarter-turn swaps the ideal endpoints and reverses the
unit-speed imaginary-axis parameter exactly. -/
theorem quarterTurn_axis (t : ℝ) : quarterTurn • axis t = axis (-t) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [quarterTurn, Algebra.algebraMap_self_apply]
  apply (div_eq_iff (UpperHalfPlane.ne_zero _)).mpr
  apply Complex.ext <;> simp [axis, Real.exp_neg, Real.exp_ne_zero]

/-- Every actual SL frame preserving the geometric axis acts on it by a
real translation or a translated reversal, proved from its real matrix. -/
theorem exists_shift_or_reverse_of_diameter (A : SL(2, ℝ))
    (hdiam : ∀ t : unitInterval, (axisCurve A t).im = 0) :
    ∃ r : ℝ, (∀ t : ℝ, A • axis t = axis (t + r)) ∨
      (∀ t : ℝ, A • axis t = axis (-t + r)) := by
  rcases diagonal_or_antidiagonal_of_diameter A hdiam with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · exact ⟨Real.log (A 0 0 ^ 2), Or.inl (smul_axis_of_offDiagonal_zero A hb hc)⟩
  · let D : SL(2, ℝ) := A * quarterTurn⁻¹
    have hbD : D 0 1 = 0 := by
      change (A.val * quarterTurn⁻¹.val) 0 1 = 0
      rw [quarterTurn_inv_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
    have hcD : D 1 0 = 0 := by
      change (A.val * quarterTurn⁻¹.val) 1 0 = 0
      rw [quarterTurn_inv_val]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
    refine ⟨Real.log (D 0 0 ^ 2), Or.inr (fun t => ?_)⟩
    rw [show A = D * quarterTurn from by dsimp [D]; group, mul_smul, quarterTurn_axis]
    exact smul_axis_of_offDiagonal_zero D hbD hcD (-t)

end WP.Geometry.HyperbolicBoundary
