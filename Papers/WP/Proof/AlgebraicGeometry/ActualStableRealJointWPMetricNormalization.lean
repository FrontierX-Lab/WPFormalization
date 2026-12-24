import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricLimit

/-! Normalization against every globally smooth upper metric and every adapted window. -/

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

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

theorem smooth_normalization (M : Hermitian.Metric (cotangent hr₁ 0))
    {W' : NormalWindows (frames hr)} (hW' : AdaptedWindows W') :
    interiorValue μ (hr := hr) (onInterior hr₁ (cotangent hr₁ 0) M) hW =
      deligneValue (restrictUpper hr M) hW' := by
  let N : InteriorSource hr := onInterior hr₁ (cotangent hr₁ 0) M
  funext i x
  by_cases hx : x ∈ smoothOpen hr i
  · obtain ⟨S, hS⟩ := separating hx
    obtain ⟨hi, he⟩ := deligne_anomaly μ (restrictUpper hr M) hW hW' hx S hS
    exact (interior_formula μ N hW hx S hi).trans he.symm
  have hy : ¬ ∃ hu : x ∈ smoothOpen hr i, finiteReading μ N hu := fun h => hx h.choose
  change interiorValue μ N hW i x = _
  rw [interiorValue, dite_eq_right hy, mul_zero, add_zero, deligneValue, dite_eq_right hx,
    deligneValue, dite_eq_right hx]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
