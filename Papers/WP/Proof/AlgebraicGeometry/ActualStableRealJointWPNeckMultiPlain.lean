import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCountableTurn

/-! All short Fenchel–Nielsen twists preserve the limiting open surface. -/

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


open ShortExit

variable (v : I → RealModel (WP.dimension g (n + 1))) {y : RealModel (WP.dimension g (n + 1))}
    (hy : complexify (WP.dimension g (n + 1)) y ∈ (domains (stable_succ h) i).coordinates.domain)
    (hv : Tendsto v (l : Filter I) (𝓝 y))
    (q : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    [∀ j, Smooth ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) (v j))).prestable.projection]
    (hf : ∀ j, UniformizedBy (stable_succ h) ((domains (stable_succ h)).curve i
      (complexify (WP.dimension g (n + 1)) (v j))) (q j))

include hx hu hy hv he hf in
theorem same_plain_waists (s : MulAut β) (κ : Raw → Raw)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (D : I → ReferencePants (R₀) (P₀) g) (B : ∀ j, ClassicalFNCoordinates (D j) 0)
    (a : I → J₀)
    (hl : Tendsto (fun j => cuff (D j) (a j) (toMarkedClass (κ (r j)))) L (𝓝 0))
    (b : I → ℝ)
    (hb : ∀ j, toMarkedClass (κ (q j)) =
      waistTurn (B j) (a j) (b j) (toMarkedClass (κ (r j)))) :
    SamePlain (Y₀ x) (Y₀ y) := by
  apply same_plain_of_alignment h₁ i l u hx hu r he v hy hv q hf (Nat.succ_pos _)
  · intro p z hz
    exact aligned_turns h i l u hx hu r he z (plain_regular h₁ i p)
      (plain_avoids h₁ i p) hz s κ hk D B a hl q b (Eventually.of_forall hb)
  intro p z hz
  have hm : Tendsto (fun j => cuff (D j) (a j) (toMarkedClass (κ (q j)))) L (𝓝 0) :=
    hl.congr' (Eventually.of_forall fun j => by simp only [hb,waistTurn_cuff])
  refine aligned_turns h i l v hy hv q hf z (plain_regular h₁ i p)
    (plain_avoids h₁ i p) hz s κ hk D B a hm r (fun j => -b j) ?_
  exact Eventually.of_forall fun j => by rw [hb,← waistTurn_add,add_neg_cancel,waistTurn_zero]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
