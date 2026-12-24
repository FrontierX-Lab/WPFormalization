import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberPhysicalTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedFibreLimit

/-! Reduction of the unmarked volume formula to the actual moving point area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)


open Filter Polynomial WP.V5.GenuineChildCut
open scoped _root_.Topology

include h in
theorem extension_eq (z : ℝ) :
    ClosedFibre.extension g z = (continuation P g).eval (2 * Real.pi ^ 2 + z / 2) := by
  have he := congrArg (Polynomial.eval (2 * Real.pi ^ 2 + z / 2))
    (divX_mul_X_add (continuation P g))
  rw [coeff_zero_eq_eval_zero, continuation_zero P h, eval_add, eval_C, add_zero,
    eval_mul, eval_X, interpolate P h, mul_comm] at he
  exact he

include h in
theorem extension_real (x : ℝ) (hx : 0 ≤ x) :
    ClosedFibre.extension g (x ^ 2) =
      (actualWPModuliMeasure g 1 (fun _ => x) Set.univ).toReal := by
  have hs : WP.Stable g 1 := by unfold WP.Stable at *; omega
  rw [extension_eq standard h, volume standard (by decide) hs _ (fun _ => hx)]
  exact continuation_point standard g (fun _ => x)

theorem full_iff_movingPoint :
    (∀ g n (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryVolumeModel P g n L) ↔
      ∀ g (hs : WP.Stable g 0),
        Tendsto (fun ε => ClosedFibre.extension g (-(2 * Real.pi - ε)^2) / ε)
          (𝓝[>] 0) (𝓝 (ClosedFibre.movingPoint hs)) := by
  rw [physical_test P]
  unfold SampleIdentity
  constructor
  · intro hv g hg
    rw [ClosedFibre.movingPoint_value, ← hv g (by unfold WP.Stable at hg; omega)]
    exact ClosedFibre.collapse_limit g
  intro hv g hg
  have he := tendsto_nhds_unique (ClosedFibre.collapse_limit g) (hv g (by unfold WP.Stable; omega))
  rw [ClosedFibre.movingPoint_value] at he
  exact mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
