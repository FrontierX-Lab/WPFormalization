import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRetainedSequence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaps

/-! Equality of the retained marked curves identifies a collision in the compactification. -/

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

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem labelled_iso {Y Z : StableMarkedCurveFamily k₀ g n}
    [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {r s : Old} (e : UniformizedBy h Y r) (f : UniformizedBy h Z s)
    (he : toModuli r = toModuli s) : Nonempty (Y ⟶ Z) :=
  (pointedEquiv h (C := Y) (C' := Z) (Comparison.algebraic_maps h)).symm.nonempty_congr.mp
    ((UniformizedBy.equivalent h _ _ e f).mp he)

theorem landing_orbit {x y : V₁} (hx : x ∈ U₁) (hy : y ∈ U₁) (t : Fin n)
    (hx₀ : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0)
    (hy₀ : (Drop.sectionAt h t).coord i ((c₁).symm y) = 0)
    [Smooth (Y₀(m₀ x)).prestable.projection] [Smooth (Y₀(m₀ y)).prestable.projection]
    {r s : Old} (e : UniformizedBy h (Y₀(m₀ x)) r) (f : UniformizedBy h (Y₀(m₀ y)) s)
    (he : toModuli r = toModuli s) :
    (Q).orbit ⟨i,x,hx⟩ = (Q).orbit ⟨i,y,hy⟩ := by
  obtain ⟨a⟩ := labelled_iso h e f he
  change (F).density i t ((c₁) ((c₁).symm x)) = 0 at hx₀
  change (F).density i t ((c₁) ((c₁).symm y)) = 0 at hy₀
  rw [ContinuousLinearEquiv.apply_symm_apply,(F).zero_iff h i t hx] at hx₀
  rw [ContinuousLinearEquiv.apply_symm_apply,(F).zero_iff h i t hy] at hy₀
  have hx' := (((F).fixed i hx a).point_eq_iff t).mpr hx₀
  have hy' := (((F).fixed i hy (𝟙 _)).point_eq_iff t).mpr hy₀
  obtain ⟨b,_,_⟩ := ((F).fixed_iff i i hx hy a (𝟙 _)).mp (hx'.trans hy'.symm)
  exact ((Q).orbit_eq _ _).mpr ⟨b⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
