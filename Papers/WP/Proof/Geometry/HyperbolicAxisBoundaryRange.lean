import Papers.WP.Proof.Geometry.HyperbolicAxisEndpoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Complex Set

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial

/-- Every actual real parameter of the hyperbolic axis is represented by an
interior compact parameter, using the explicit logistic inverse to logit. -/
theorem exists_verticalParameter (s : ℝ) :
    ∃ t : unitInterval, ∃ ht : t ∈ Ioo (0 : unitInterval) 1,
      verticalPoint t ht = axis s := by
  have he : 0 < Real.exp s := Real.exp_pos s
  have hd : 0 < 1 + Real.exp s := by linarith
  have ht0 : 0 < Real.exp s / (1 + Real.exp s) := div_pos he hd
  have ht1 : Real.exp s / (1 + Real.exp s) < 1 :=
    (div_lt_one hd).mpr (by linarith)
  let t : unitInterval := ⟨Real.exp s / (1 + Real.exp s), ht0.le, ht1.le⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 := ⟨ht0, ht1⟩
  have hratio : (t : ℝ) / (1 - t) = Real.exp s := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr ht1))).mpr
    change Real.exp s / (1 + Real.exp s) =
      Real.exp s * (1 - Real.exp s / (1 + Real.exp s))
    field_simp [hd.ne']
    ring
  refine ⟨t, ht, ?_⟩
  rw [verticalPoint_eq_axis, hratio, Real.log_exp]

/-- The interior range is exactly the Cayley image of the original complete
SL-translated hyperbolic axis, rather than only a subarc of that geodesic. -/
theorem axisCurve_interior_range (A : SL(2, ℝ)) (w : ℂ) :
    (∃ t : unitInterval, t ∈ Ioo (0 : unitInterval) 1 ∧ axisCurve A t = w) ↔
      ∃ s : ℝ, cayley (A • axis s) = w := by
  constructor
  · rintro ⟨t, ht, hw⟩
    refine ⟨Real.log ((t : ℝ) / (1 - t)), ?_⟩
    rw [← verticalPoint_eq_axis t ht, ← axisCurve_eq_cayley A t ht]
    exact hw
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, he⟩ := exists_verticalParameter s
    refine ⟨t, ht, ?_⟩
    rw [axisCurve_eq_cayley A t ht, he]
    exact hs

/-- The identity translate is exactly the real diameter, with the required
orientation from -1 to +1 in the original compact parameter. -/
theorem axisCurve_identity (t : unitInterval) : axisCurve 1 t = 2 * (t : ℝ) - 1 := by
  apply Complex.ext <;>
    norm_num [axisCurve, axisNumerator, axisDenominator, Complex.div_re,
      Complex.div_im, Complex.normSq_apply, Matrix.one_apply]
  ring

end WP.Geometry.HyperbolicBoundary
