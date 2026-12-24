import Papers.WP.Proof.Geometry.HyperbolicCompactifiedAxis

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Complex Set

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial

/-- The Cayley map of the actual Möbius action, with all denominators justified
by the original upper-half-plane action. -/
theorem cayley_smul (A : SL(2, ℝ)) (z : ℍ) :
    cayley (A • z) =
      (((A 0 0 : ℂ) - I * A 1 0) * z + ((A 0 1 : ℂ) - I * A 1 1)) /
      (((A 0 0 : ℂ) + I * A 1 0) * z + ((A 0 1 : ℂ) + I * A 1 1)) := by
  have hd : (A 1 0 : ℂ) * z + A 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero A z
  have hn : ((A • z : ℍ) : ℂ) - I =
      (((A 0 0 : ℂ) - I * A 1 0) * z + ((A 0 1 : ℂ) - I * A 1 1)) /
      ((A 1 0 : ℂ) * z + A 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rw [div_sub' hd]
    congr 1
    ring
  have hp : ((A • z : ℍ) : ℂ) + I =
      (((A 0 0 : ℂ) + I * A 1 0) * z + ((A 0 1 : ℂ) + I * A 1 1)) /
      ((A 1 0 : ℂ) * z + A 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rw [div_add' _ _ _ hd]
    congr 1
    ring
  rw [cayley, hn, hp, div_div_div_cancel_right₀ hd]

/-- A genuine point of the vertical axis corresponding to an interior compact
parameter. Its two endpoint limits will be supplied by the actual compact curve. -/
def verticalPoint (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) : ℍ :=
  ⟨⟨0, (t : ℝ) / (1 - t)⟩, div_pos ht.1 (sub_pos.mpr ht.2)⟩

theorem verticalPoint_eq_axis (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    verticalPoint t ht = axis (Real.log ((t : ℝ) / (1 - t))) := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rfl
  · exact (Real.exp_log (div_pos ht.1 (sub_pos.mpr ht.2))).symm

/-- The compact curve is pointwise exactly the Cayley image of the actual
SL-translated hyperbolic axis on its whole interior. -/
theorem axisCurve_eq_cayley (A : SL(2, ℝ)) (t : unitInterval)
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    axisCurve A t = cayley (A • verticalPoint t ht) := by
  rw [cayley_smul]
  have hreal : (1 : ℝ) - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  have hc : (1 : ℂ) - (t : ℝ) ≠ 0 := by exact_mod_cast hreal
  have hn : ((A 0 0 : ℂ) - I * A 1 0) * (verticalPoint t ht : ℂ) +
      ((A 0 1 : ℂ) - I * A 1 1) = axisNumerator A t / (1 - (t : ℝ)) := by
    apply (eq_div_iff hc).mpr
    apply Complex.ext <;>
      simp only [verticalPoint, axisNumerator, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, UpperHalfPlane.coe_mk]
    all_goals field_simp [hreal]; ring
  have hd : ((A 0 0 : ℂ) + I * A 1 0) * (verticalPoint t ht : ℂ) +
      ((A 0 1 : ℂ) + I * A 1 1) = axisDenominator A t / (1 - (t : ℝ)) := by
    apply (eq_div_iff hc).mpr
    apply Complex.ext <;>
      simp only [verticalPoint, axisDenominator, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, UpperHalfPlane.coe_mk]
    all_goals field_simp [hreal]; ring
  rw [hn, hd, div_div_div_cancel_right₀ hc]
  rfl

end WP.Geometry.HyperbolicBoundary
