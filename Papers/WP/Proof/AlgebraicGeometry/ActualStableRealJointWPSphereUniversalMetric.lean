import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeValue

/-! Construct the smooth hyperbolic source and its actual genus-zero potential. -/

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

variable {n : ℕ} (h : 2 < 2 * 0 + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
open Physical.Boundary
local notation "U₀" => Surface.genusZero_uniformizes h

variable (μ : SourceMetric h) {W : NormalWindows (frames h)} (hW : AdaptedWindows W)

theorem sphere_smooth (i : Index (families (stable_succ h))) :
    ContDiffOn ℝ ∞ (hyperbolicSquare h U₀ i) (valid (stable_succ h) i) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3, by omega⟩
  exact fun x hx => (Surface.Sphere.Universal.square_smooth i x hx).contDiffWithinAt

def markedSphereMetric : InteriorSource h :=
  hyperbolicMetric h U₀ (sphere_smooth h)

theorem sphere_value : interiorValue μ (markedSphereMetric h) hW = rawValue μ U₀ hW :=
  hyperbolic_value μ hW U₀ (sphere_smooth h)

theorem sphere_invariant :
    InvariantDifference h 0 (interiorValue μ (markedSphereMetric h) hW) := by
  rw [sphere_value]
  apply raw_invariant
  intro i x hx
  let _ := hx.2
  obtain ⟨S⟩ := disk_system h ((domains h).curve i (complexify _ x))
  exact ⟨S, raw_integrable μ U₀ hx S⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
