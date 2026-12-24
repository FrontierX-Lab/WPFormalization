import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldAxisLower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistDiskSlope

/-! Both logarithmic derivative estimates hold uniformly along a fixed-width tube. -/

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

local notation "mk₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₁)
local notation "fresh" v:max => Projection.total F i (c₁ v) (o₁(c₁ v) ≫ mk₁ 0)
local notation "prior" v:max t:max => o₀(old v) ≫ mk₀ t
local notation "axisAt" ρ:max a:max b:max l:max s:max =>
  hyperbolicAxis (Subtype.val (lift ρ (b * a))) l s
local notation "waistAt" y:max f:max w:max => Projection.total F i (c₁ y) (plane h₁ i f w)

set_option maxHeartbeats 1900000 in
-- Shrink the tube to keep subdiscs and their parabolic separation witnesses in one chart.
theorem waist_axis_slopes {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i x = 0) :
    ∃ (H : E → Point X₀) (c : Point X₀ → E) (r ε C : ℝ), 0 < r ∧ 0 < ε ∧ 0 < C ∧
      Germ H c (old x, 0) ∧ H (old x, 0) = o₀(old x) ≫ mk₀ t ∧
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
          ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j) ∧
        chartIn h i H c r y (prior y t) ∧ chartIn h i H c r y (fresh y) ∧
        waistTube h i H c t r ε y ∧
        ∀ (hs' : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
          (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs' ρ) (a b : β),
          pslConjugateOrInverse ((P₁).generator 0) a →
          pslConjugateOrInverse ((P₁).generator t.succ) b →
          ∀ (hd : 2 < |Matrix.trace (lift ρ (b * a)).val.val|) (s : ℝ),
          physicalLength (ρ.val.hom (b * a)) < ε →
          ∀ z ∈ ball (axisAt ρ a b hd s) ε,
          let A := (c (prior y t)).2
          let B := (c (fresh y)).2
          let f := waistRead h i e c
          ∀ q : ℂ, q = A ∨ q = B →
            z.im * ‖deriv f (z : ℂ) / (f z - q)‖ ≤
              C * Real.log (4 * r / ‖B - A‖) := by
  obtain ⟨H,c,r,R,hr,hR,hH,ht,hU⟩ := waist_axis_lower h i hx t hz
  let δ := R / 2
  let η := min δ (tubeInner δ)
  let ε := η / 4
  have hδ : 0 < δ := half_pos hR
  have hη : 0 < η := lt_min hδ (tube_inner_pos hδ)
  have hεδ : ε < δ := lt_of_lt_of_le (by unfold ε; linarith : ε < η) (min_le_left _ _)
  have hεR : ε < R := hεδ.trans (half_lt_self hR)
  refine ⟨H,c,r,ε,12 / tubeStep δ,hr,by unfold ε; positivity,
    div_pos (by norm_num) (tube_step_pos hδ),hH,ht,?_⟩
  filter_upwards [hU,(c₁).continuous.continuousAt.eventually
    ((Q i).coordinates.isOpen.eventually_mem hx)] with y hy hy'
  obtain ⟨hG,hu,hv,hT,_⟩ := hy
  refine ⟨hG,hu,hv,?_,?_⟩
  · intro hs' ρ e a b ha hb hL hd s z hz'
    exact hT hs' ρ e a b ha hb (hL.trans hεR) hd s z (ball_subset_ball hεR.le hz')
  intro hs' ρ e a b ha hb hd s hL z hz' A B f q hq
  let Z := axisAt ρ a b hd s
  let d := lift ρ (b * a)
  have hdisp : dist Z (d.val • Z) = physicalLength (ρ.val.hom (b * a)) := by
    unfold Z d
    rw [hyperbolicAxis_displacement]
    unfold physicalLength translationLength
    simp only [lift_smul]
  have hw : dist z Z < ε := mem_ball.mp hz'
  have h₂ : d.val • z ∈ ball z η := by
    have he : dist (d.val • Z) (d.val • z) = dist Z z :=
      (isometry_smul ℍ d.val).dist_eq _ _
    rw [mem_ball,dist_comm]
    have hlt : dist Z (d.val • Z) < ε := hdisp.trans_lt hL
    unfold ε at hw hlt
    linarith only [hw,he,hlt,hη,dist_comm Z z,dist_triangle z Z (d.val • z),
      dist_triangle Z (d.val • Z) (d.val • z)]
  have h₃ : ∀ w ∈ ball z δ, chartIn h i H c r y (waistAt y e w) := by
    intro w hw'
    apply hT hs' ρ e a b ha hb (hL.trans hεR) hd s w
    have hh := mem_ball.mp hw'
    change dist w Z < R
    unfold δ at hh hεδ
    linarith only [hh,hw,hεδ,dist_triangle w z Z]
  have hfin := waist_disk_slopes h i hy' e t hG hu hv d hd hδ
    (min_le_left _ _) (min_le_right _ _) h₂ h₃ q hq
  rw [div_mul_eq_mul_div]
  exact hfin

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
