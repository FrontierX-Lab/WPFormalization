import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeRerootLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteMatrixReroot

/-! The actual normalized Brownian sphere with its measured root. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding
open MeasureTheory
open scoped unitInterval

/-- All auxiliary volume marks remain in the distance matrices, so
the equality after rerooting includes the full volume measure. -/
theorem joint_normalized_measured_reroot :
    let μ := normalizedFiniteSnakeLaw.toMeasure
    μ.map (fun w => measuredUnitSphereAt w 0) =
      (μ.prod (volume : Measure I)).map
        (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) := by
  intro μ
  exact measured_brownian_reroot_of_original_finite_mark_laws μ
    (original_empirical_reroot_of_finite_distance_matrices μ
      originalNormalizedFiniteRerootMatrices)

end WP.V5.Brownian.MeasuredReroot
