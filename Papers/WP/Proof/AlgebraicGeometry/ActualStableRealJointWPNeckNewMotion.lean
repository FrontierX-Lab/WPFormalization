import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckOldNodeFree

/-! Motion over a retained node after avoiding the extra point in two test sequences. -/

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

theorem new_motion (u : I → C₀) {x : C₀} (hx : c₁ x ∈ U₁)
    (hu : Tendsto u H₀ (𝓝 x)) (t : Fin n) (hz : (Drop.sectionAt h t).coord i x = 0)
    (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j))
    (hn : ¬ Smooth (Y₀(m₀ (c₁ x))).prestable.projection)
    (s : I → Old) [∀ j, Smooth (Y₀(c₀ (M(u j)))).prestable.projection]
    (f : ∀ j, UniformizedBy h (Y₀(c₀ (M(u j)))) (s j)) (R : I → ℍ → ℍ)
    (hr : ∀ j v w, dist (R j v) (R j w) ≤ dist v w)
    (heq : ∀ j z w, OrbitSurface.projection (Δ(r j)) z = OrbitSurface.projection (Δ(r j)) w →
      oldChart h (f j) (R j z) = oldChart h (f j) (R j w))
    (hs : ∀ j z, plane h idx (f j) z ≠ ((F) i).point (c₁ (u j)) ≫ (F).position i →
      ∃ w, oldChart h (f j) (R j w) = oldChart h (f j) z) :
    ∃ p : Point (G₀).prestable.curve, p o ∉ (π₀).smoothLocus ∧
      MotionLimit l (fun j y => plane h idx (f j) (R j y)) p (fun j => Δ(r j)) := by
  have hx' : c₀ (M x) ∈ (P idx).coordinates.domain := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (F).mapsChart i hx
  have hu' := (c₁).continuous.continuousAt.tendsto.comp hu
  have hv := (c₀).symm.continuous.continuousAt.tendsto.comp
    ((((F).analytic i) _ hx).continuousAt.tendsto.comp hu')
  obtain ⟨z,w,p,q,hp,hq,ho,hc,hd⟩ := witness_nodes h idx l (fun j => M(u j)) hx' hv s f
    (by rwa [ContinuousLinearEquiv.apply_symm_apply])
  have hp' : p ≠ (o₀(m₀ (c₁ x))) ≫ (m₁) t := by
    intro he
    apply hp
    rw [he,Scheme.Hom.comp_apply]
    exact Sheet.mark_regular (G₀) _ _
  have hq' := ho t
  rw [ContinuousLinearEquiv.apply_symm_apply] at hq'
  obtain ⟨z',hc'⟩ := lift_retained_point h i l u hx hu t hz s f R hs hp' z hc
  obtain ⟨w',hd'⟩ := lift_retained_point h i l u hx hu t hz s f R hs hq' w hd
  refine ⟨p,hp,?_⟩
  exact node_thin h idx l (fun j => M(u j)) hx' hv s f h₁ r
    (fun j => Y₁(c₁ (u j))) e R hr
    (fun j z w hzw => plane_eq_of_chart h i (f j) (heq j z w hzw))
    (z := z') (w := w') (p := p) (q := q) hp hq hc' hd'


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
