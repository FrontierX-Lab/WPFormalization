import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckFixedSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll

/-! A labelled limit of a contracted node detects the collision divisor. -/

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

theorem node_span {I : Type} (l : Ultrafilter I) (u : I → Model (WP.dimension g (n + 1)))
    {x : Model (WP.dimension g (n + 1))} (hx : x ∈ (Q i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x)) (t : Fin n) (p : Point (G₁).prestable.curve)
    (hp : p (IsLocalRing.closedPoint ℂ) ∉ (G₁).prestable.projection.smoothLocus)
    (a : I → Point (G₁).prestable.curve) (b : I → Point (G₀).prestable.curve)
    (ha : Converges a (l : Filter I) p)
    (hb : Converges b (l : Filter I) ((o₀(m₀ x)) ≫ (G₀).prestable.marks t))
    (he : ∀ᶠ j in (l : Filter I), ∃ z : Point (L).curve,
      z ≫ (L).projection = ((F) i).point (u j) ∧ z ≫ (L).toLeft = a j ≫ (D₀).c ∧
      z ≫ (L).toRight = b j) :
    (Drop.sectionAt h t).coord i ((c₁).symm x) = 0 := by
  let _ := (Q i).affine
  let _ := (P idx).affine
  have h₁' := ha.map (D₀).c (g := fun j => a j ≫ (D₀).c) (Eventually.of_forall fun _ => rfl)
  have h₂ : PointLimit (fun j => ((F) i).point (u j)) l (((F) i).point x) :=
    fun s => ((((F) i).regular x hx).self_of_nhds s).continuousAt.tendsto.comp hu
  have h₃ : Converges b l (((((F) i).point x) ≫ (L).right) ≫ (G₀).prestable.marks t) := by
    rw [((F) i).right _ hx]
    exact hb
  have h₄ := span_mark_limit (L) l t h₁' h₃ h₂ he
  rw [((F) i).left _ hx] at h₄
  exact Drop.node_section h i hx t p hp h₄


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
