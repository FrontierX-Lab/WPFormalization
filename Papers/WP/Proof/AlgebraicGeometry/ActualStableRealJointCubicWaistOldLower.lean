import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldEmbedding
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldSpread

/-! Quantitative escape from either marked centre in the actual old-fibre coordinate. -/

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
local notation "P₀₀" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P₀₀ idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀₀ idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀₀ idx)) y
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

local notation "X₁" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "pr₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "pr₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "old" y:max => m₀ (c₁ y)

local notation "W" => Model (WP.dimension g n)
local notation "E" => W × ℂ
local notation "Germ" => System.FamilyGerm (P := domains h) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve}
    {c : Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

variable {y : RealModel (WP.dimension g (n + 1))}
    (hy : complexify (WP.dimension g (n + 1)) y ∈ (Drop.source h i).coordinates.domain)
    [Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)).prestable.projection]
local notation "Y" => Y₀(old y)
local notation "U" => Y₁(c₁ y)
local notation "p" => o₀(old y)
local notation "j₀" => pullback.fst pr₀ (p)
local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "j₁" => pullback.fst pr₁ (o₁(c₁ y))
local notation "T" u:max => Projection.total F i (c₁ y) (Surface.point u ≫ j₁)
local notation "z₀" => Projection.total F i (c₁ y) (o₁(c₁ y) ≫ mk₁ 0)
local notation "z₁" t:max => o₀(old y) ≫ mk₀ t
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (e : UniformizedBy (stable_succ h)
      ((domains (stable_succ h)).curve i (complexify (WP.dimension g (n + 1)) y)) ρ)
local notation "X" w:max => Projection.total F i (c₁ y) (plane h₁ i e w)

include hy in
theorem waist_disk_lower (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c r y (z₁ t)) (hb : chartIn h i H c r y (z₀))
    (d : Δ ρ) (hd : 2 < |Matrix.trace d.val.val|) {z : ℍ} {δ : ℝ}
    (hz : (d : SL₂) • z ∈ ball z δ)
    (he : ∀ w ∈ ball z δ, chartIn h i H c r y (X w)) :
    (c (z₁ t)).2 ≠ (c (z₀)).2 ∧
    ∀ q ∈ ball (0 : ℂ) r, ∃ w ∈ ball z δ,
      max (dist q (c (z₁ t)).2) (dist q (c (z₀)).2) / 2 < dist (c (X w)).2 q := by
  have hr : 0 < r := pos_of_mem_ball ha.2.1
  have hu {v : Point X₀} (hv : chartIn h i H c r y v) : chartIn h i H c (2 * r) y v :=
    ⟨hv.1,ball_subset_ball (by linarith) hv.2.1,hv.2.2⟩
  obtain ⟨hab,f,hi,hf,hm,hp⟩ := waist_disk_pair h i hy e t hH (hu ha) (hu hb)
  exact ⟨hab,fun _ hq => waist_disk_spread (Δ ρ) d hd ha.2.1 hb.2.1 hab f hf hi hm hz
    (fun w => (c (X w)).2) (fun w hw => hp w (hu (he w hw))) hq⟩

include hy in
theorem waist_disk_bounds (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c r y (z₁ t)) (hb : chartIn h i H c r y (z₀))
    (d : Δ ρ) (hd : 2 < |Matrix.trace d.val.val|) {z : ℍ} {δ : ℝ}
    (hz : (d : SL₂) • z ∈ ball z δ)
    (he : ∀ w ∈ ball z δ, chartIn h i H c r y (X w)) :
    (∃ w ∈ ball z δ, ‖(c (z₀)).2 - (c (z₁ t)).2‖ / 2 < ‖(c (X w)).2 - (c (z₁ t)).2‖) ∧
    (∃ w ∈ ball z δ, ‖(c (z₀)).2 - (c (z₁ t)).2‖ / 2 < ‖(c (X w)).2 - (c (z₀)).2‖) := by
  have hh := (waist_disk_lower h i hy e t hH ha hb d hd hz he).2
  obtain ⟨w,hw,hw'⟩ := hh _ ha.2.1
  obtain ⟨v,hv,hv'⟩ := hh _ hb.2.1
  rw [dist_self,max_eq_right dist_nonneg,dist_comm,dist_eq_norm,dist_eq_norm] at hw'
  rw [dist_self,max_eq_left dist_nonneg,dist_eq_norm,dist_eq_norm] at hv'
  exact ⟨⟨w,hw,hw'⟩,v,hv,hv'⟩

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
