import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNativeSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBoundedCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMetric

/-! The genus-zero potential and its changes of frame on every smooth chart. -/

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

open Extension
variable {h} (μ : SourceMetric h) {i : Index (families h)}
  {x : RealModel (WP.dimension 0 n)} (hx : x ∈ smoothOpen h i)
  {W : NormalWindows (frames h)} (hW : AdaptedWindows W)
  (hf : FlatAtSites h (forget h).nodeLocus μ)

include hf hx in
theorem sphere_value_smooth :
    ContDiffAt ℝ ∞ (interiorValue μ (markedSphereMetric h) hW i) x :=
  native_value_smooth μ (markedSphereMetric h) hW U₀ hx (fun _ _ _ => rfl) hf

def sphereScalar (hμ : FlatAtSites h (forget h).nodeLocus μ) : Scalar h 0 :=
  scalarFromDifference (sphere_invariant h μ hW)
    (fun _ _ hy => sphere_value_smooth μ hy hW hμ)

theorem sphere_scalar_raw (hμ : FlatAtSites h (forget h).nodeLocus μ) :
    (sphereScalar μ hW hμ).value = rawValue μ U₀ hW :=
  sphere_value h μ hW

theorem sphere_scalar_exists (h₀ : 2 < 2 * 0 + n) :
    ∃ (ν : SourceMetric h₀) (_ : FlatAtSites h₀ (specialSites h₀) ν)
      (A : NormalWindows (frames h₀)) (ha : AdaptedWindows A) (N : Scalar h₀ 0),
        N.value = rawValue ν (Surface.genusZero_uniformizes h₀) ha := by
  obtain ⟨ν, hn⟩ := thick_metric h₀
  obtain ⟨A, ha⟩ := adapted_windows (frames h₀) h₀
  exact ⟨ν, hn, A, ha, _, sphere_scalar_raw ν ha (flat_nodes h₀ hn)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
