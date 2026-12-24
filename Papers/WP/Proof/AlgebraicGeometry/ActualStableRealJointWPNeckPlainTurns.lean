import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkedAlignment

/-! Conformal equivalence of all components after forgetting the node pairings. -/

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
theorem same_plain_turns (s : MulAut β) (κ : Raw → Raw)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (hc : ∀ j, pairMoment 0 t.succ (toModuli (κ (r j))) < turnRadius ^ 2 / 2)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in L, pairMoment 0 t.succ (toModuli (κ (r j))) < ε)
    (b : I → ℝ)
    (hb : ∀ j, toMarkedClass (κ (q j)) = pairTurn h₁ 0 t.succ (b j) (toMarkedClass (κ (r j)))) :
    SamePlain (Y₀ x) (Y₀ y) := by
  apply same_plain_of_alignment h₁ i l u hx hu r he v hy hv q hf (Nat.succ_pos _)
    (marked_alignment h i l u hx hu r he s κ hk hs t hc hm q b hb)
  have hr (j : I) := undo_turn h hs t (b j) _ _ (hb j)
  have hm' (j : I) : pairMoment 0 t.succ (toModuli (κ (q j))) =
      pairMoment 0 t.succ (toModuli (κ (r j))) := (hr j).2
  exact marked_alignment h i l v hy hv q hf s κ hk hs t
    (fun j => (hm' j).trans_lt (hc j))
    (fun ε hε => (hm ε hε).mono fun j hj => (hm' j).trans_lt hj) r (fun j => -b j)
    (fun j => (hr j).1)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
