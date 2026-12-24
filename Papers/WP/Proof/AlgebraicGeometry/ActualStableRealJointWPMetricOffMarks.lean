import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricSequence

/-! On a smooth fibre the moving mark leaves the upper boundary off the disk centres. -/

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

theorem sheet_valid (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (S.disk k).r) (hne : z ≠ 0) :
    letI := hx.2
    (S.patch k).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁) (c₀ x, z) ∈
      valid hr₁ (S.patch k).i := by
  let _ := hx.2
  let D := S.patch k
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hz)
  have hB : B.point = D.disk.point z := D.position z hz
  have : IsIso B.contract :=
    B.unchanged (fun t ht => hne (D.isolated z hz t (hB.symm.trans ht)))
  have hu : Smooth B.source.prestable.projection := by
    rw [← B.over_base]
    infer_instance
  rw [(S.patch k).sheet_at R₀ hx.1 D₀ (atlas hr) (atlas hr₁) hz]
  change complexify d₁ ((complexify d₁).symm (D.a z)) ∈
      (domains hr₁ D.i).coordinates.domain ∧
    Smooth ((domains hr₁).curve D.i
      (complexify d₁ ((complexify d₁).symm (D.a z)))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨((select hr).choose D.i).inside (D.lands z), hu⟩

theorem isolates_marks (S : Sys) : S.Isolates (Set.range (Y).prestable.marks) := by
  rintro k t ht ⟨s,hs⟩
  exact (S.patch k).isolated t ht s hs.symm

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
