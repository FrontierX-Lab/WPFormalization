import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticDegree

/-! Simultaneous global and fibrewise evaluations on the very same truncations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

attribute [local instance] finiteType
open scoped Real
open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
open Extension

open Sparse.Quintic

private theorem stable : 2 < 2 * 3 + 0 := by decide

local notation "ξ" => complexify (WP.dimension 3 0)

/-- For each truncation the sixteen actual residuals give the entire error
in the corrected global moment. Stabilization on a smooth fibre only uses
a bound depending on that fibre. -/
theorem corrected_sixteen :
    ∃ B : ℕ → FormTwo stable,
      (∀ j, cuspClass stable (B j) = StableReal.Joint.logarithmic stable) ∧
      (∀ j, testedMoment (B j) (approximation (markedMetric stable) j) -
        3 / 16 * baseMoment (B j) = -374629 / 5160960 + weightedResidual) ∧
      ∀ (i : Index (families stable)) (p : RealModel (WP.dimension 3 0))
        (hp : p ∈ smoothOpen stable i),
      letI := hp.2
      ∃ S : Forget.Fibre.System (forget stable) ((domains stable).curve i (ξ p)),
      ∀ᶠ j in atTop, ∀ u v w t : RealModel (WP.dimension 3 0),
        π ^ 3 * ((∑ k, ∫ z : ℂ, diskCube hp.1 S k (approximation (markedMetric stable) j)
            (ξ u) (ξ v) (ξ w) (ξ t) z) - 3 / 16 * actualRealContinuousWedge 2 2
             ((B j).val.val i p) ((B j).val.val i p) ![u, v, w, t]) =
          6 * (∑ k, ∫ z, diskCovariance hp.1 S k (ξ u) (ξ v) (ξ w) (ξ t) z) := by
  obtain ⟨B,hB,hf⟩ := genus_three_corrected stable rfl rfl
  refine ⟨B,hB,fun j => ?_,hf⟩
  rw [weighted_degree]
  exact corrected_moment _ _ (hB j)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
