import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistPaired
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistFormAligned
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldReadContour

/-! Express the actual spin covector on one horizontal period. -/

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

open scoped Real
local notation "Ω" => (2 * (π : ℂ) * Complex.I)


open Drop Drop.Genus Physical Physical.Boundary Physical.Liouville
attribute [local instance] finiteType
local notation "position" => spinPosition h (i := i)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g (n + 1)) v


open WP.Geometry.HyperbolicBoundary
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 4000000 in
-- Both the old two-pole extension and the waist coefficient refer to this one actual tangent.
theorem waist_gap_line {y : V} (hi : y ∈ interior h i)
    [Smooth (Y₁(c₁ y)).prestable.projection] (t : Fin n) {a₀ : ℝ} (K : MeasuredCut h t a₀)
    (hK : ActualReflection h₁ K.J) (hN : GoodPotential h₁ K.N)
    {r R η : ℝ} (hr : 0 < r) (hη : 0 < η) (hR : R ≤ η / 4)
    (hG : ∀ w ∈ closedBall (0 : ℂ) (2 * r), Germ H c (old y, w) ∧
      ∀ j, j ≠ t → H (old y, w) ≠ o₀(old y) ≫ mk₀ j)
    (hU : chartIn h i H c r y (prior y t)) (hB : chartIn h i H c r y (fresh y))
    {u : V} (hu : fderiv ℝ ((F).chartMap i) y u = 0)
    {a : ℂ} (hs : let D := (c (fresh y)).2 - (c (prior y t)).2
                  (fderiv ℂ (c ∘ position) (c₁ y) (c₁ u)).2 = D * (Ω + D * a))
    (flow : MarkedFlow h₁ i y) (hc : MarkedFlow.Control h₁ i flow)
    (e : UniformizedBy h₁ (Y₁(c₁ y)) (flow.f y)) (M : SL₂) {T A : SL₂} {d : β}
    (hA : NormalizesImageAxis (flow.f y).val d (M * A))
    (hw : ∀ z : ℍ, e.choose.symm ((op (flow.f y)) (M • z)) =
        flow.anchor (referenceProjection R₁ ((flow.U y).symm z)))
    (ht : ∀ z : ℍ, flow.U y (flow.F.symm (diskLift flow.b.toSL2R (diskRead T z))) = A • z)
    {G : ℂ → ℂ} {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hg : DifferentiableOn ℂ G (ball 0 (2 * (η / 4)))) :
    let L := physicalLength ((flow.f y).val.hom d)
    let f := waistRead h i e c ∘ waistDevelop (M * A)
    let U := (c (prior y t)).2
    let B := (c (fresh y)).2
    (∀ w ∈ ball (0 : ℂ) (2 * (η / 4)), Complex.exp (G w) = f w - U) →
    (∀ w ∈ ball (0 : ℂ) (η / 4), G (w + L) - G w = k * Ω) →
    (∀ z ∈ ball (0 : ℂ) R,
      chartIn h i H c r y (waistAt y e (waistAxis (M * A) z)) ∧
      f z ∈ ball 0 r ∧ ‖B - U‖ < ‖f z - U‖) →
    ∀ (v : V) (p : ℝ), (∀ s ∈ Icc (0 : ℝ) L, waistShift p + s ∈ ball (0 : ℂ) R) →
      K.spinGap i y u v = fderiv ℝ (K.moment i) y v -
        2 * (∫ s in (0 : ℝ)..L, k * (Ω + (B - U) * a) /
          deriv G (waistShift p + s) * flow.waistLineQ T v p s).re := by
  intro L f U B he hn hd v p hp
  have hs' : (fderiv ℂ (c ∘ position) (c₁ y) (c₁ u)).2 =
      spinRate (B - U) + (B - U) ^ 2 * a := by
    change _ = (B - U) * (Ω + (B - U) * a) at hs
    rw [hs,spinRate]
    ring
  obtain ⟨S,hS⟩ := waist_paired_form h i hi t K hK hN hG hU hB hu hs'
  obtain ⟨J,hJ,hq,hv⟩ := hS v
  have h₀ : waistShift p ∈ ball (0 : ℂ) (η / 4) := by
    have h₁' := hp 0 ⟨le_rfl,hA.1.le⟩
    rw [Complex.ofReal_zero,add_zero] at h₁'
    exact ball_subset_ball hR h₁'
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :=
    (hG z (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 2 * r) hz))).1
  have hb (s : ℝ) (hs : s ∈ Icc 0 L) :=
    flow.waist_aligned_line h i S hi.1 e M hc hw ht hh p s (hd _ (hp s hs)).1 v
  have h₁' := waist_read_contour h i e t hB.2.1 d (M * A) hA p hJ hq
    (fun s hs => ball_subset_ball (by linarith : R ≤ 2 * (η / 4)) (hp s hs))
    (fun s hs => (hd _ (hp s hs)).2.1) hg he (hn _ h₀) hk
    (fun s hs => (hd _ (hp s hs)).2.2) hb ((B - U) * a)
  rw [h₁'.2]
  exact hv

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
