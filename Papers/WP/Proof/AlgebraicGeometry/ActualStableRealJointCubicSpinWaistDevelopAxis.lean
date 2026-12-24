import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldDerivative
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

/-! Transport an arbitrary normalized axial frame to the canonical hyperbolic tube. -/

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

open Surface.Path
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem waist_frame_action (ρ : Raw) (d : β) (A : SL₂)
    (ha : NormalizesImageAxis ρ.val d A) (z : ℍ) :
    (lift ρ d).val • (A • z) = A • diagonal (physicalLength (ρ.val.hom d)) • z := by
  conv_lhs => rw [lift_smul,ha.2]
  change (A * diagonal (physicalLength (ρ.val.hom d)) * A⁻¹) • (A • z) = _
  rw [mul_smul,inv_smul_smul,mul_smul]

theorem waist_frame_axis (ρ : Raw) (d : β) (A : SL₂)
    (ha : NormalizesImageAxis ρ.val d A)
    (hd : 2 < |Matrix.trace (lift ρ d).val.val|) :
    ∃ s : ℝ, ∀ t : ℝ, A • axis t = hyperbolicAxis (lift ρ d).val hd (t + s) := by
  apply Axial.Uniqueness.axis_eq_shift (lift ρ d).val hd (conjugateAxis A)
    (isometry_conjugateAxis A) (physicalLength (ρ.val.hom d)) ha.1
  intro t
  rw [conjugateAxis,waist_frame_action h ρ d A ha,diagonal_axis]
  rfl

theorem waist_axis_deck (ρ : Raw) (d : β) (A : SL₂)
    (ha : NormalizesImageAxis ρ.val d A) {w : ℂ} (hw : 0 < (waistExp w).im) :
    waistAxis A (w + (physicalLength (ρ.val.hom d) : ℝ)) = (lift ρ d).val • waistAxis A w := by
  rw [waistAxis,waistAxis,waist_exp_diagonal hw,waist_frame_action h ρ d A ha]

theorem waist_axis_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : Raw) (d : β) (A : SL₂),
      NormalizesImageAxis ρ.val d A → ∀ hd : 2 < |Matrix.trace (lift ρ d).val.val|,
      ∃ s : ℝ, ∀ w : ℂ, |w.im| < η →
        0 < (waistExp w).im ∧ ‖waistExp w‖ ≤ 2 * (waistExp w).im ∧
        waistAxis A w ∈ ball (hyperbolicAxis (lift ρ d).val hd (w.re + s)) ε := by
  obtain ⟨η,hη,hδ⟩ := waist_exp_control hε
  refine ⟨η,hη,fun ρ d A ha hd => ?_⟩
  obtain ⟨s,hs⟩ := waist_frame_axis h ρ d A ha hd
  refine ⟨s,fun w hw => ?_⟩
  obtain ⟨hpos,h₂,h₃⟩ := hδ w hw
  refine ⟨hpos,h₂,?_⟩
  rw [mem_ball,← hs,waistAxis,(isometry_smul ℍ A).dist_eq]
  exact h₃

variable {y : RealModel (WP.dimension g (n + 1))}
    {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    [Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)).prestable.projection]
    (e : UniformizedBy (stable_succ h) ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) y)) ρ)

theorem waist_develop_period (c : Point X₀ → E) (d : β) (A : SL₂)
    (ha : NormalizesImageAxis ρ.val d A) {w : ℂ} (hw : 0 < (waistExp w).im) :
    (waistRead h i e c ∘ waistDevelop A) (w + (physicalLength (ρ.val.hom d) : ℝ)) =
      (waistRead h i e c ∘ waistDevelop A) w := by
  have he : OrbitSurface.projection (Δ ρ) ((lift ρ d).val • waistAxis A w) =
      OrbitSurface.projection (Δ ρ) (waistAxis A w) :=
    OrbitSurface.projection_smul (Δ ρ) (lift ρ d) _
  simp only [Function.comp_apply,waistRead,waistDevelop,UpperHalfPlane.ofComplex_apply,
    waist_axis_deck h ρ d A ha hw,plane,he]

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
