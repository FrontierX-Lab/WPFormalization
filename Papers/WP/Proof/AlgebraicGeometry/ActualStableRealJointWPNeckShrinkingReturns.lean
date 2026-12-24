import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortWindow

/-! Uniform return maps away from every shrinking seam, including reflected markings. -/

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
open Forget Forget.Fibre Collision Clutch.Contract IsManifold Physical Physical.Origin

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g (n + 1) (stable_succ h)
local notation "R₀" => actualWPReference g (n + 1) (stable_succ h)
local notation "V₀" => RealModel (WP.dimension g (n + 1))
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families (stable_succ h)))
local notation "c₀" => complexify (WP.dimension g (n + 1))
local notation "Y₀" y:max => Pieces.curve (domains (stable_succ h)) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ h)) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains (stable_succ h)
  i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] PointedPrestableFamily.lfp PointedPrestableFamily.proper


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing Brody
open Physical.Surgery
local notation "β" => Deck (Subtype.val R₀)

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g (n + 1)))
    {x : RealModel (WP.dimension g (n + 1))}
    (hx : complexify (WP.dimension g (n + 1)) x ∈ (domains (stable_succ h) i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)
variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    [∀ j, Smooth ((domains (stable_succ h)).curve i (complexify (WP.dimension g (n + 1)) (u
      j))).prestable.projection]
    (he : ∀ j, UniformizedBy (stable_succ h) ((domains (stable_succ h)).curve i (complexify
      (WP.dimension g (n + 1)) (u j))) (r j))


open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Reflection Developing.Mirror
open WP.V5.Local.CoreMarking
local notation "o₀" => UpperHalfPlane.I


local notation "J₀" => Fin (WP.dimension g (n + 1))

include hx hu in
theorem shrinking_returns (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus)
    (hc : Converges (fun j => plane h₁ i (he j) (z j)) L p)
    (s : MulAut β) (κ : Raw → Raw)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (D : I → ReferencePants (R₀) (P₀) g) (F : ∀ j, ClassicalFNCoordinates (D j) 0)
    (a : I → J₀)
    (hl : Tendsto (fun j => cuff (D j) (a j) (toMarkedClass (κ (r j)))) L (𝓝 0))
    (B : ℝ) :
    ∀ᶠ j in L, ∀ (v : Raw) (t : ℝ),
      toMarkedClass (κ v) = waistTurn (F j) (a j) t (toMarkedClass (κ (r j))) →
      ∃ k : PSL2, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => k • z) ∧
        ∀ d : β, ∀ w ∈ closedBall (z j) B, (r j).val.hom d • w ∈ closedBall (z j) B →
          v.val.hom d = k * (r j).val.hom d * k⁻¹ := by
  let b (j : I) := s ((D j).axis (a j)).deck
  have hd (j : I) : cuff (D j) (a j) (toMarkedClass (κ (r j))) =
      physicalLength ((r j).val.hom (b j)) := by
    rw [← Origin.chart_length (F j),(F j).actualLength,hk,mirror_length]
  have hb : ∀ᶠ j in L, 0 < physicalLength ((r j).val.hom (b j)) := by
    refine Eventually.of_forall fun j => ?_
    rw [← hd,← Origin.chart_length (F j)]
    exact ((F j).chart _).property _
  simp_rw [hd] at hl
  obtain ⟨R,hR⟩ := preconnected_window B
  filter_upwards [short_chamber h₁ i l u hx hu r he z hp hc b hb hl R] with j hj v t hv
  obtain ⟨U,hU,hn,hin,hout⟩ := hR (z j)
  have ha : ∀ w ∈ U, ∀ d : β,
      physicalLength ((κ (r j)).val.hom ((D j).axis (a j)).deck) <
        dist ((r j).val.hom d • w) ((r j).val.hom (b j) • (r j).val.hom d • w) := by
    intro w hw d
    rw [hk,mirror_length]
    exact hj w (hout hw) d
  obtain ⟨k,hs,ht⟩ := mirrored_patch h s κ hk (F j) (a j) (r j) v hU hn ha t hv
  exact ⟨k,hs,fun d w hw hd' => ht d w (hin hw) (hin hd')⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
