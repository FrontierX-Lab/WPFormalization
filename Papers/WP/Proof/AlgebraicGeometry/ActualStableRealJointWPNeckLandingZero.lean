import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortMoment

/-! The vanishing paired moment forces the specified section to vanish. -/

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

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem landing_zero (z : I → V₁) {x : V₁} (hx : x ∈ U₁)
    (hz : Tendsto z H₀ (𝓝 x)) (hz' : ∀ j, z j ∈ U₁) (t : Fin n)
    (r : I → Raw) [∀ j, Smooth (Y₁(z j)).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(z j)) (r j))
    (hc : ∀ j, pairMoment 0 t.succ (toModuli (r j)) < turnRadius ^ 2 / 2)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in H₀, pairMoment 0 t.succ (toModuli (r j)) < ε) :
    (Drop.sectionAt h t).coord i ((c₁).symm x) = 0 := by
  choose a b ha hb hp he using fun j =>
    short_moment h (r j) 0 t.succ turnRadius_pos (min_le_left _ _) (min_le_right _ _) (hc j)
  have hd : Tendsto (fun j => physicalLength ((r j).val.hom (b j * a j))) H₀ (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm (ε ^ 2 / 2) (by positivity)] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_pos (hp j).1]
    nlinarith [he j]
  let u := fun j => (c₁).symm (z j)
  have hu : Tendsto u H₀ (𝓝 ((c₁).symm x)) := ((c₁).symm.continuous.tendsto _).comp hz
  have H (j : I) : ∃ _ : Smooth (Y₁(c₁ (u j))).prestable.projection,
      UniformizedBy h₁ (Y₁(c₁ (u j))) (r j) := by
    rw [show c₁ (u j) = z j from (c₁).apply_symm_apply _]
    exact ⟨inferInstance,e j⟩
  choose hs ee using H
  let _ : ∀ j, Smooth ((domains h₁).curve i (c₁ (u j))).prestable.projection := hs
  exact short_collision h i l u (by simpa using hx) hu
    (fun j => by simpa [u] using hz' j) t r ee a b ha hb (fun j => (hp j).1) hd


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
