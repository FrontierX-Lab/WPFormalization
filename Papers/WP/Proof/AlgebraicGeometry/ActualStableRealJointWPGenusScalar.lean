import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNativeSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBoundedCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeValue

/-! Construct the smooth hyperbolic source and its actual all-genus potential. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
open Physical.Boundary
local notation "U₀" => Surface.uniformizes h

variable (μ : SourceMetric h) {W : NormalWindows (frames h)} (hW : AdaptedWindows W)

theorem marked_value : interiorValue μ (markedMetric h) hW = rawValue μ U₀ hW :=
  hyperbolic_value μ hW U₀ (hyperbolicSquare_smooth h U₀)

theorem marked_invariant :
    InvariantDifference h 0 (interiorValue μ (markedMetric h) hW) := by
  rw [marked_value]
  apply raw_invariant
  intro i x hx
  let _ := hx.2
  obtain ⟨S⟩ := disk_system h ((domains h).curve i (complexify _ x))
  exact ⟨S, raw_integrable μ U₀ hx S⟩

open Extension
variable {h} (μ : SourceMetric h) {i : Index (families h)}
  {x : RealModel (WP.dimension g n)} (hx : x ∈ smoothOpen h i)
  {W : NormalWindows (frames h)} (hW : AdaptedWindows W)
  (hf : FlatAtSites h (forget h).nodeLocus μ)

include hf hx in
theorem marked_value_smooth :
    ContDiffAt ℝ ∞ (interiorValue μ (markedMetric h) hW i) x :=
  native_value_smooth μ (markedMetric h) hW U₀ hx (fun _ _ _ => rfl) hf

def markedScalar (hμ : FlatAtSites h (forget h).nodeLocus μ) : Scalar h 0 :=
  scalarFromDifference (marked_invariant h μ hW)
    (fun _ _ hy => marked_value_smooth μ hy hW hμ)

theorem marked_scalar_raw (hμ : FlatAtSites h (forget h).nodeLocus μ) :
    (markedScalar μ hW hμ).value = rawValue μ U₀ hW :=
  marked_value h μ hW

theorem marked_scalar_exists (h₀ : 2 < 2 * g + n) :
    ∃ (ν : SourceMetric h₀) (_ : FlatAtSites h₀ (specialSites h₀) ν)
      (A : NormalWindows (frames h₀)) (ha : AdaptedWindows A) (N : Scalar h₀ 0),
        N.value = rawValue ν (Surface.uniformizes h₀) ha := by
  obtain ⟨ν, hn⟩ := thick_metric h₀
  obtain ⟨A, ha⟩ := adapted_windows (frames h₀) h₀
  exact ⟨ν, hn, A, ha, _, marked_scalar_raw ν ha (flat_nodes h₀ hn)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
