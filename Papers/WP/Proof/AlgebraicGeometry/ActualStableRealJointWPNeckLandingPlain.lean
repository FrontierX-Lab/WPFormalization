import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainTurns

/-! Conformal comparison of limiting smooth loci under unmarked shrinking twists. -/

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

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (T : ℍ ≃ₜ ℍ) (ht : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    T ((a : PSL2) • z) = (s a : PSL2) • T z)


include he hk ht in
theorem landing_plain (hs : 2 < 2 * g + (n + 1 - 2))
    (z w : I → V₁) {x y : V₁} (hx : x ∈ U₁) (hy : y ∈ U₁)
    (hz : Tendsto z H₀ (𝓝 x)) (hw : Tendsto w H₀ (𝓝 y))
    (t : Fin n)
    (p q : I → Raw) [sz : ∀ j, Smooth (Y₁(z j)).prestable.projection]
    [sw : ∀ j, Smooth (Y₁(w j)).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(z j)) (p j))
    (f : ∀ j, UniformizedBy h₁ (Y₁(w j)) (q j))
    (hc : ∀ j, pairMoment 0 t.succ (toModuli (κ (p j))) < turnRadius ^ 2 / 2)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in H₀, pairMoment 0 t.succ (toModuli (κ (p j))) < ε)
    (ha : ∀ j, ∃ a : ℝ, toModuli (κ (q j)) =
      forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ a (toMarkedClass (κ (p j))))) :
    SamePlain (Y₁(x)) (Y₁(y)) := by
  choose b hb using ha
  choose q' hq' he' using fun j => mirror_witness h s he κ hk T ht (q j) (f j) _ (hb j)
  have h₁' : ∀ j, Smooth (((domains h₁).curve i (c₁ ((c₁).symm (z j))))).prestable.projection := by
    intro j
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact sz j
  have h₂' : ∀ j, Smooth (((domains h₁).curve i (c₁ ((c₁).symm (w j))))).prestable.projection := by
    intro j
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact sw j
  have hp : ∀ j, UniformizedBy h₁ (((domains h₁).curve i (c₁ ((c₁).symm (z j))))) (p j) := by
    intro j
    have hj := e j
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! hj
  have hq : ∀ j, UniformizedBy h₁ (((domains h₁).curve i (c₁ ((c₁).symm (w j))))) (q' j) := by
    intro j
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! hq' j
  change SamePlain ((domains h₁).curve i x) ((domains h₁).curve i y)
  have h := same_plain_turns h i l (fun j => (c₁).symm (z j)) (x := (c₁).symm x)
    (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact ((Drop.select h).choose i).inside hx)
    (((c₁).symm.continuous.tendsto x).comp hz) p hp
    (fun j => (c₁).symm (w j)) (y := (c₁).symm y) (by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ((Drop.select h).choose i).inside hy)
    (((c₁).symm.continuous.tendsto y).comp hw) q' hq s κ hk hs t hc hm b he'
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
