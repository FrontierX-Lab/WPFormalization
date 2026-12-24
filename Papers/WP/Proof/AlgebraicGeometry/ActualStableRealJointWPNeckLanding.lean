import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckModuliTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNodeSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitCusp

/-! The landing chart computes the position of the forgotten point in the retained family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve Q i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

theorem landing_point {x : V₁} (hx : x ∈ U₁) :
    ((F).fixed i hx (𝟙 _)).point ≫ pullback.fst (π₀) (o₀(m₀ x)) =
      ((F) i).point x ≫ (F).position i := by
  have he := (F).fixed_position i hx (𝟙 _)
  change ((F).fixed i hx (𝟙 _)).point ≫ 𝟙 _ ≫ pullback.fst (π₀) (o₀(m₀ x)) = _ at he
  rwa [Category.id_comp] at he

theorem landing_mark {x : V₁} (hx : x ∈ U₁) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0) :
    ((F) i).point x ≫ (F).position i = (o₀(m₀ x)) ≫ (m₁) t := by
  change (F).density i t ((c₁) ((c₁).symm x)) = 0 at hz
  rw [ContinuousLinearEquiv.apply_symm_apply, (F).zero_iff h i t hx] at hz
  let B := (F).fixed i hx (𝟙 _)
  have ht := (B.point_eq_iff t).mpr hz
  rw [← landing_point h i hx, ht]
  exact pullback.lift_fst _ _ _

theorem avoiding_at {x : V₁} (hx : x ∈ U₁) {r : Raw}
    [Smooth (Y₁ x).prestable.projection] (e : UniformizedBy h₁ (Y₁ x) r)
    {y : V₀} (hy : y = m₀ x) [Smooth (Y₀ y).prestable.projection]
    {u : Old} (f : UniformizedBy h (Y₀ y) u) {K : Set ℍ}
    (ho : ∀ z ∈ K, (oldChart h f z).point ≫ pullback.fst (π₀) (o₀ y) ≠
      ((F) i).point x ≫ (F).position i) : Avoiding h u r K := by
  subst y
  let B := (F).fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection := ‹Smooth (Y₁ x).prestable.projection›
  refine ⟨_, _, B, _, e, f, fun z hz he => ?_⟩
  apply ho z hz
  rw [he]
  exact landing_point h i hx


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
