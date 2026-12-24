import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricApproximation

/-! Restrict metrics from the canonical upper atlas to the forgetful shrinkings. -/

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

def restrictUpper (M : Hermitian.Metric (cotangent hr₁ 0)) : SourceMetric hr := by
  refine (⟨M.normSq, fun i z hz => M.positive i z (((select hr).choose i).inside hz),
    fun i => (M.smooth i).mono ((select hr).choose i).inside, ?_⟩ :
    Hermitian.Metric (Pieces.line (arrows hr) 0))
  intro a z hz
  have hx := a.branch.source hz
  have hy := a.branch.target (a.branch.change.map_source hz)
  obtain ⟨e,he⟩ := exists_iso_of_point hx hy (a.branch.left z hz) (a.branch.right z hz)
  have hx' : z ∈ (domains hr₁ a.i).coordinates.domain := ((select hr).choose _).inside hx
  have hy' : a.branch.change z ∈ (domains hr₁ a.j).coordinates.domain :=
    ((select hr).choose _).inside hy
  obtain ⟨w, hw⟩ := (realizes_iso R₁ hx' hy' e).exists
  let b : Arrow R₁ := ⟨a.i, a.j, z, a.branch.change z, w, hx', hy', hw.1, hw.2.1⟩
  have hh : z ∈ (diagram R₁).overlap b := b.branch.center
  have ht : M.normSq a.i z = Complex.normSq ((Pieces.line R₁ 0).changeFrame b z) *
      M.normSq a.j (b.branch.change z) := M.compatible b z hh
  have hf : (Pieces.line R₁ 0).changeFrame b z = factor R₁ a.i a.j 0 (b.branch.point z) :=
    (Pieces.marked R₁).changeFrame_eq 0 (Pieces.frames R₁ 0) b hh
  have hf' : (Pieces.line (arrows hr) 0).changeFrame a z =
      factor (arrows hr) a.i a.j 0 (a.branch.point z) :=
    (Pieces.marked (arrows hr)).changeFrame_eq 0 (Pieces.frames (arrows hr) 0) a hz
  have hw' : b.branch.point z = w := b.branch.at_center
  have hy'' : b.branch.change z = a.branch.change z := b.branch.maps_center
  rw [hf, hw', hy'', factor_point hx' hy' e hw 0] at ht
  change M.normSq a.i z = Complex.normSq ((Pieces.line (arrows hr) 0).changeFrame a z) *
    M.normSq a.j (a.branch.change z)
  rw [hf', factor_point hx hy e he 0]
  exact ht

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
