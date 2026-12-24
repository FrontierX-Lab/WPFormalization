import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSingleCollision

/-! All marks specialize to smooth retained points along a labelled collision. -/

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

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.WeilPetersson
open Axial Axial.Classification
local notation "β" => Deck (Subtype.val R₁)
local notation "C₀" => RealModel (WP.dimension g (n + 1))
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

theorem projected_mark {x : V₁} (hx : x ∈ U₁) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0) (k : Fin (n + 1)) :
    ∃ d : Fin n, ((o₁ x) ≫ (G₁).prestable.marks k) ≫ (D₀).c =
      (o₁ x) ≫ (D₀).old.prestable.marks d := by
  rw [Category.assoc]
  cases k using Fin.cases with
  | zero =>
    change (F).density i t ((c₁) ((c₁).symm x)) = 0 at hz
    rw [ContinuousLinearEquiv.apply_symm_apply,(F).zero_iff h i t hx] at hz
    exact ⟨t,hz⟩
  | succ j => exact ⟨j,by rw [(D₀).marks]⟩

theorem retained_mark_regular (u : I → V₁) {x : V₁} (hx : x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0) (k : Fin (n + 1))
    (a : I → Point (G₁).prestable.curve) (b : I → Point (G₀).prestable.curve)
    {p : Point (G₀).prestable.curve}
    (ha : Converges a H₀ ((o₁ x) ≫ (G₁).prestable.marks k))
    (hb : Converges b H₀ p)
    (he : ∀ᶠ j in H₀, ∃ z : Point (L).curve,
      z ≫ (L).projection = ((F) i).point (u j) ∧ z ≫ (L).toLeft = a j ≫ (D₀).c ∧
      z ≫ (L).toRight = b j) : p o ∈ (π₀).smoothLocus := by
  let _ := (Q i).affine
  let _ := (P idx).affine
  obtain ⟨d,hd⟩ := projected_mark h i hx t hz k
  have h₁' := ha.map (D₀).c (g := fun j => a j ≫ (D₀).c) (Eventually.of_forall fun _ => rfl)
  rw [hd,← ((F) i).left _ hx] at h₁'
  have h₂ : PointLimit (fun j => ((F) i).point (u j)) l (((F) i).point x) :=
    fun s => ((((F) i).regular x hx).self_of_nhds s).continuousAt.tendsto.comp hu
  have h₃ := span_mark_limit (L).flip l d hb h₁' h₂ (by
    filter_upwards [he] with j hj
    obtain ⟨z,hz',ha',hb'⟩ := hj
    exact ⟨z,hz',hb',ha'⟩)
  rw [h₃,Scheme.Hom.comp_apply]
  exact Sheet.mark_regular (G₀) _ _


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
