import Papers.WP.Proof.Topology.Clutching.ComplexPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Actual nonzero complex loops with arbitrary base value, compared to the
original project covering-space winding without selecting an argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Analysis.WindingLogIntegral
open Set Topology WP.CircleLift
open scoped unitInterval

/-- Normalize the true phase of a complex path by its nonzero initial value. -/
def normalizedComplexPath (h : ℝ → ℂ) (hc : ContinuousOn h (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) : Path (1 : Circle) 1 where
  toFun t := phase (h t) (hn t t.property) / phase (h 0) (hn 0 (by simp))
  continuous_toFun := by
    let f : C(I, ℂ) := ⟨fun t => h t, hc.domRestrict⟩
    exact (phaseMap f (fun t => hn t t.property)).continuous.div' continuous_const
  source' := div_self' _
  target' := by
    have hp : phase (h 1) (hn 1 (by simp)) = phase (h 0) (hn 0 (by simp)) := by
      apply Circle.ext
      simp only [phase_coe, he]
    change phase (h 1) _ / phase (h 0) _ = 1
    rw [hp, div_self']

theorem normalizedComplexPath_phase_div (h : ℝ → ℂ) (hc : ContinuousOn h (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) (t : I) :
    normalizedComplexPath h hc hn he t =
      phase (h t / h 0) (div_ne_zero (hn t t.property) (hn 0 (by simp))) :=
  (phase_div _ _ _ _).symm

/-- The actual radial phase of exp(z) is the circle exponential of Im(z). -/
theorem phase_exp (z : ℂ) : phase (Complex.exp z) (Complex.exp_ne_zero z) = Circle.exp z.im := by
  apply Circle.ext
  rw [phase_coe, Complex.norm_exp, Circle.coe_exp]
  rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.exp_mul_I, ← Complex.ofReal_exp]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero z.re))

end WP.Analysis.WindingLogIntegral
