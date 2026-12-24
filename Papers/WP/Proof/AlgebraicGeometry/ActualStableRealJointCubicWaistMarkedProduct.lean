import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistConjugate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistAlignment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldAutomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistDistance

/-! Realize the same normalized short period in the two marked presentations. -/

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
set_option maxHeartbeats 2100000 in
-- The marked product for the geometric disc can differ from the one for the actual flow.
theorem waist_marked_product {y : V} [Smooth (Y₁(c₁ y)).prestable.projection]
    (t : Fin n) {a₀ : ℝ} (K : MeasuredCut h t a₀)
    (flow : MarkedFlow h₁ i y) (hc : MarkedFlow.Control h₁ i flow) (hy : y ∈ K.strip i) :
    ∃ (d : β) (A T M : SL₂) (e : UniformizedBy h₁ (Y₁(c₁ y)) (flow.f y)) (a b : β),
      let L := physicalLength ((flow.f y).val.hom d)
      pslConjugateOrInverse ((P₁).generator 0) a ∧
      pslConjugateOrInverse ((P₁).generator t.succ) b ∧
      NormalizesImageAxis (flow.f y).val (b * a) (M * A) ∧
      physicalLength ((flow.f y).val.hom (b * a)) = L ∧
      (∀ z : ℍ, e.choose.symm ((op (flow.f y)) (M • z)) =
        flow.anchor (referenceProjection R₁ ((flow.U y).symm z))) ∧
      NormalizesImageAxis (flow.f y).val d A ∧ (∀ u : β, ∀ k : ℕ, 2 ≤ k → u ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i y = L ^ 2 / 2 ∧
      (∀ z : ℍ, flow.U y (flow.F.symm (diskLift flow.b.toSL2R (diskRead T z))) = A • z) ∧
      (∀ z : ℍ, diskRead T (Axial.diagonal L • z) = flow.deck d (diskRead T z)) ∧
      ∀ v, fderiv ℝ (K.moment i) y v =
        L * (∫ s in (0 : ℝ)..L, 2 * (flow.waistLogQ T v s).re) := by
  obtain ⟨d,A,T,⟨a,b,ha,hb,rfl⟩,hA,hp,hL,hs,hm,ht,hd,hv⟩ :=
    K.waist_product_period flow hc hy
  obtain ⟨e,J,hJ,hj⟩ := flow.waist_alignment
  obtain ⟨M,hM,hc'⟩ := waist_automorphism_lift h₁ (flow.f y) J hJ
  obtain ⟨a',ha',hu⟩ := hc' 0 a ha
  obtain ⟨b',hb',hv'⟩ := hc' t.succ b hb
  obtain ⟨hN,he⟩ := waist_normal_conjugate (flow.f y) M A hu hv' hA
  refine ⟨b*a,A,T,M,e,a',b',ha',hb',hN,he,fun z => ?_,hA,hp,hL,hs,hm,ht,hd,hv⟩
  exact (congrArg e.choose.symm (hM z)).trans (hj z)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
