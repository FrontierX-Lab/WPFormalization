import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldFactor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelopAxis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistShift

/-! The contour moment in the shifted axial frame of the marked product. -/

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

open Surface.Path
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped Real
local notation "Ω" => (2 * (π : ℂ) * Complex.I)
local notation "len" d:max => physicalLength (ρ.val.hom d)
local notation "Xf" A:max => waistRead h i e c ∘ waistDevelop A
local notation "B₀" => Prod.snd (c (z₀))
local notation "U₀" t:max => Prod.snd (c (z₁ t))

theorem waist_read_contour (t : Fin n) {r : ℝ}
    (hB : B₀ ∈ ball (0 : ℂ) r)
    (d : β) (A : SL₂) (hA : NormalizesImageAxis ρ.val d A) (u : ℝ)
    {J q : ℂ → ℂ} (hJ : AnalyticOnNhd ℂ J (ball 0 r))
    (hf : ∀ w ∈ ball (0 : ℂ) r, w ≠ U₀ t → w ≠ B₀ → J w = (w - B₀) * (w - U₀ t) * q w)
    {R : ℝ} (hR : ∀ s ∈ Icc (0 : ℝ) (len d), waistShift u + s ∈ ball (0 : ℂ) R)
    (ho : ∀ s ∈ Icc (0 : ℝ) (len d), (Xf A) (waistShift u + s) ∈ ball (0 : ℂ) r)
    {G : ℂ → ℂ} {k : ℤ} (hG : DifferentiableOn ℂ G (ball 0 R))
    (he : ∀ w ∈ ball (0 : ℂ) R, Complex.exp (G w) = (Xf A) w - U₀ t)
    (hk : G (waistShift u + len d) - G (waistShift u) = k * Ω)
    (hs : k = 1 ∨ k = -1)
    (hd : ∀ s ∈ Icc (0 : ℝ) (len d), ‖B₀ - U₀ t‖ < ‖(Xf A) (waistShift u + s) - U₀ t‖)
    {q₁ : ℝ → ℂ} (hq : ∀ s ∈ Icc (0 : ℝ) (len d),
      q₁ s = q ((Xf A) (waistShift u + s)) * deriv (Xf A) (waistShift u + s) ^ 2)
    (δ : ℂ) :
    IntervalIntegrable
      (fun s : ℝ => k * (Ω + δ) / deriv G (waistShift u + s) * q₁ s) volume 0 (len d) ∧
      (∫ s in (0 : ℝ)..(len d), k * (Ω + δ) / deriv G (waistShift u + s) * q₁ s) =
        (Ω + δ) * Ω * J B₀ := by
  have hu : 0 < (waistExp (waistShift u)).im := by
    have hv := waist_exp_shift u 0
    rw [Complex.ofReal_zero,add_zero] at hv
    rw [hv,waist_plane_eq,Complex.mul_im]
    simp
  have hp := waist_develop_period h i e c d A hA hu
  have hi := waist_complex_contour hA.1 hR hB hJ hf ho hp hd hG he hk
  obtain ⟨h₁',h₂⟩ := waist_contour_factor hA.1 hR hG he hq hi (k * (Ω + δ))
  refine ⟨h₁',h₂.trans ?_⟩
  rcases hs with rfl|rfl <;> push_cast <;> ring

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
