import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreMetric


/-! Stokes for a four-pointed sphere with positively oriented boundary periods. -/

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

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open Physical.Liouville.Puncture Moving.FibreIntegral Metric

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
variable {i : Index (families h₄)} {x : Model (WP.dimension 0 4)}
local notation "Y" => Pieces.curve (domains h₄) i x

theorem fourth_stokes (S : Forget.Fibre.System (forget h₄) (Y))
    (β : Fin S.size → ℂ → ℂ →L[ℝ] ℝ)
    (hs : ∀ a z, z ∈ ball (0 : ℂ) (S.disk a).small.r →
      (∀ t, (S.disk a).point z ≠ (Y).prestable.marks t) → ContDiffAt ℝ ∞ (β a) z)
    (he : ∀ a b z, z ∈ ((S.disk a).small.change (S.disk b).small).source →
      (∀ t, (S.disk a).point z ≠ (Y).prestable.marks t) →
        β a z = (β b (((S.disk a).small.change (S.disk b).small) z)).comp
          (fderiv ℝ ((S.disk a).small.change (S.disk b).small) z))
    (hi : ∀ a, Integrable (fun z => S.weight a a z * Plane.curl (β a) z))
    (r : Fin 4 → ℝ)
    (hp : ∀ a t, (S.disk a).point 0 = (Y).prestable.marks t →
      ∃ ε > 0, Tendsto (fun n : ℕ => ∫ z in ball (0 : ℂ) ε,
        Plane.exterior (annulus (n + 1)) (β a) z) atTop (𝓝 (r t))) :
    (∑ a, ∫ z, S.weight a a z * Plane.curl (β a) z) = -∑ t, r t :=
  PuncturedStokes.stokes S β hs hi r hp he

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
