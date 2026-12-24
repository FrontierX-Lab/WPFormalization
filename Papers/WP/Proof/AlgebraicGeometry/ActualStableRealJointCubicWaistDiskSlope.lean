import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSlope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldLower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldAvoid

/-! Logarithmic derivative bounds at both marks of the actual old disc. -/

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

set_option maxHeartbeats 1500000 in
-- The two centres can use different witnesses in the same hyperbolic tube.
include hy in
theorem waist_disk_slopes (t : Fin n) {r : ℝ}
    (hH : ∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (ha : chartIn h i H c r y (z₁ t)) (hb : chartIn h i H c r y (z₀))
    (d : Δ ρ) (hd : 2 < |Matrix.trace d.val.val|) {z : ℍ} {δ : ℝ}
    (hδ : 0 < δ) {η : ℝ} (hη : η ≤ δ) (ht : η ≤ tubeInner δ)
    (hz : (d : SL₂) • z ∈ ball z η)
    (he : ∀ w ∈ ball z δ, chartIn h i H c r y (X w)) :
    let a := (c (z₁ t)).2
    let b := (c (z₀)).2
    let f := waistRead h i e c
    ∀ q : ℂ, q = a ∨ q = b →
      z.im * ‖deriv f ↑z / (f z - q)‖ ≤
        12 * Real.log (4 * r / ‖b - a‖) / tubeStep δ := by
  intro a b f q hq
  have hh := fun w (hw : w ∈ ball z η) => he w (ball_subset_ball hη hw)
  have hne := (waist_disk_lower h i hy e t hH ha hb d hd hz hh).1
  have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hr : 0 < r := pos_of_mem_ball ha.2.1
  have hc (w : ℍ) (hw : w ∈ ball z δ) : AnalyticAt ℂ f ↑w :=
    waist_read_chart h i hy e (fun u hu => (hH u
      (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 2 * r) hu))).1) w (he w hw)
  have hf (w : ℍ) : f w = (c (X w)).2 := by
    change waistRead h i e c w = _
    rw [waistRead,UpperHalfPlane.ofComplex_apply]
  have hg (w : ℍ) (hw : w ∈ ball z δ) : f w - q ≠ 0 := by
    have ho := waist_disk_avoid h i hy e t ha hb (he w hw)
    rw [hf]
    exact sub_ne_zero.mpr (hq.elim (fun eq => ho.1.trans_eq eq.symm)
      fun eq => ho.2.trans_eq eq.symm)
  have hb' (w : ℍ) (hw : w ∈ ball z δ) : ‖f w - q‖ < 2 * r := by
    have hq' : ‖q‖ < r := mem_ball_zero_iff.mp
      (hq.elim (fun eq => eq.symm ▸ ha.2.1) fun eq => eq.symm ▸ hb.2.1)
    rw [hf]
    exact (norm_sub_le _ _).trans_lt
      ((add_lt_add (mem_ball_zero_iff.mp (he w hw).2.1) hq').trans_eq (two_mul r).symm)
  have hw' : ∃ w ∈ ball z (tubeInner δ), ‖b - a‖ / 2 < ‖f w - q‖ := by
    obtain ⟨hw₁,hw₂⟩ := waist_disk_bounds h i hy e t hH ha hb d hd hz hh
    rcases hq with rfl|rfl
    · obtain ⟨w,hw,hl⟩ := hw₁
      exact ⟨w,ball_subset_ball ht hw,by rw [hf]; exact hl⟩
    obtain ⟨w,hw,hl⟩ := hw₂
    exact ⟨w,ball_subset_ball ht hw,by rw [hf]; exact hl⟩
  have hu := tube_log_slope (f := fun w => f w - q) hδ hr hn
    (fun w hw => (hc w hw).sub analyticAt_const) hg hb' hw'
  rwa [deriv_sub_const] at hu

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
