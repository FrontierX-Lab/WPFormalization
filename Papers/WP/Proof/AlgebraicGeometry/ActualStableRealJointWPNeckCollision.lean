import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLength
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLabelledImage

/-! The vanishing length of a waist separating two marks detects their collision divisor. -/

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
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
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

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "oldV" => RealModel (WP.dimension g n)
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "β" => Deck (Subtype.val R₁)
local notation "o" => IsLocalRing.closedPoint ℂ

open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification

theorem short_collision {I : Type} (l : Ultrafilter I) (u : I → V)
    {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain) (hu : Tendsto u (l : Filter I) (𝓝 x))
    (hv : ∀ j, c₁ (u j) ∈ (Q i).coordinates.domain)
    (t : Fin n) (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j)) (a b : I → β)
    (ha : ∀ j, pslConjugateOrInverse ((P₁).generator 0) (a j))
    (hb : ∀ j, pslConjugateOrInverse ((P₁).generator t.succ) (b j))
    (hp : ∀ j, 0 < physicalLength ((r j).val.hom (b j * a j)))
    (hd : Tendsto (fun j => physicalLength ((r j).val.hom (b j * a j))) (l : Filter I) (𝓝 0)) :
    (Drop.sectionAt h t).coord i x = 0 := by
  classical
  let c j := lift (r j) (b j * a j)
  choose z hz using fun j => (realize_length h (r j) (b j * a j) (hp j)).2
  have hc : ∀ j, 2 < |Matrix.trace (c j).val.val| :=
    fun j => (realize_length h (r j) (b j * a j) (hp j)).1
  have hd' : Tendsto (fun j => dist (z j) ((c j).val • z j)) (l : Filter I) (𝓝 0) :=
    hd.congr' (Eventually.of_forall fun j => (hz j).symm)
  choose hs s f w d hw using fun j => labelled_image h i _ (hv j) (e j) (z j)
    t (a j) (b j) (ha j) (hb j) (c₀ (M(u j))) (ContinuousLinearEquiv.apply_symm_apply _ _)
  let _ := hs
  exact short_stabilization h i l u hx hu t r e z c (Eventually.of_forall hc) hd' s f w d
    (Eventually.of_forall fun j => (hw j).1)
    (Eventually.of_forall fun j => (hw j).2.1)
    (Eventually.of_forall fun j => (hw j).2.2)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
