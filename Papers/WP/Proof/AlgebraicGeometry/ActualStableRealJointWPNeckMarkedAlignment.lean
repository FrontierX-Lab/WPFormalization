import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadEquiv
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingExclusion

/-! The collapsing marked twist identifies the ordinary points of both limiting curves. -/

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
include hx hu in
theorem marked_alignment (s : MulAut β) (κ : Raw → Raw)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (hc : ∀ j, pairMoment 0 t.succ (toModuli (κ (r j))) < turnRadius ^ 2 / 2)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in L, pairMoment 0 t.succ (toModuli (κ (r j))) < ε)
    (q : I → Raw) (b : I → ℝ)
    (hb : ∀ j, toMarkedClass (κ (q j)) = pairTurn h₁ 0 t.succ (b j) (toMarkedClass (κ (r j))))
    (p : Plain (Y₀ x)) (z : I → ℍ) (hz : Reads h₁ i l u r he z p) :
    ∃ k : I → PSL2, Carries h₁ l r z q k := by
  have hp : (0 : Fin (n + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
  choose D a hF ha hl using fun j => active_frame h₁ hs hp (toMarkedClass (κ (r j))) (hc j)
  let F (j : I) := Classical.choice (hF j)
  refine aligned_turns h i l u hx hu r he z (plain_regular h₁ i p)
    (plain_avoids h₁ i p) hz s κ hk D F a ?_ q b ?_
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm (ε ^ 2 / 2) (by positivity)] with j hj
    have heq := (active_read h₁ hs (F j) (ha j) _ (hl j)).1
    rw [BorderedWP.forgetMarking_rep] at heq
    rw [Real.dist_eq,sub_zero,← sq_lt_sq₀ (abs_nonneg _) hε.le,sq_abs]
    linarith
  exact Eventually.of_forall fun j => (hb j).trans (pairTurn_eq h₁ hs (F j) (ha j) _
    (hl j) (b j))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
