import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeValue

/-! Construct the smooth hyperbolic source and its actual four-point potential. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)


local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "U₄" => Surface.genusZero_uniformizes h₄
open Surface.Sphere

variable (μ : SourceMetric h₄) {W : NormalWindows (frames h₄)} (hW : AdaptedWindows W)

theorem four_smooth (i : Index (families (stable_succ h₄))) :
    ContDiffOn ℝ ∞ (hyperbolicSquare h₄ U₄ i) (valid (stable_succ h₄) i) :=
  fun x hx => (Surface.Sphere.square_smooth i x hx).contDiffWithinAt

def fourMetric : InteriorSource h₄ :=
  hyperbolicMetric h₄ U₄ four_smooth

theorem four_value : interiorValue μ fourMetric hW = rawValue μ U₄ hW :=
  hyperbolic_value μ hW U₄ four_smooth

theorem four_invariant : InvariantDifference h₄ 0 (interiorValue μ fourMetric hW) := by
  rw [four_value]
  apply raw_invariant
  intro i x hx
  let _ := hx.2
  obtain ⟨S⟩ := disk_system h₄ ((domains h₄).curve i (complexify _ x))
  exact ⟨S, raw_integrable μ U₄ hx S⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
