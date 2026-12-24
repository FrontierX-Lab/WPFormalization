import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreReadoutOrientation

/-! Domination of a countable family of nonnegative weights by their total. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget


variable {ι E : Type} [Countable ι] [MeasurableSpace E] {μ : Measure E}
  (a : ι → E → ℝ) (f : E → ℝ) (ha : ∀ i x, 0 ≤ a i x)
  (hm : ∀ i, Measurable (a i)) (hs : ∀ x, Summable (fun i => a i x))
  (hl : ∀ x, ∑' i, a i x ≤ 1) (hf : Integrable f μ)

include ha hm hl hf in
theorem split_bound : Integrable (fun x => (∑' i, a i x) * f x) μ := by
  apply hf.bdd_mul (Measurable.tsum hm).aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun i => ha i x))]
    exact hl x

include ha hm hs hl hf in
theorem split_sum : HasSum (fun i => ∫ x, a i x * f x ∂μ)
    (∫ x, (∑' i, a i x) * f x ∂μ) := by
  have hi := split_bound a (fun x => ‖f x‖) ha hm hl hf.norm
  have he (x : E) : ∑' i, a i x * ‖f x‖ = (∑' i, a i x) * ‖f x‖ := tsum_mul_right
  refine hasSum_integral_of_dominated_convergence (F := fun i x => a i x * f x)
    (f := fun x => (∑' i, a i x) * f x) (fun i x => a i x * ‖f x‖)
    (fun i => (hm i).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_ ?_ ?_ ?_
  · exact fun i => Eventually.of_forall fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (ha i x)]
  · exact Eventually.of_forall fun x => (hs x).mul_right _
  · simp_rw [he]
    exact hi
  · exact Eventually.of_forall fun x => (hs x).hasSum.mul_right _

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
