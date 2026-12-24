import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShrinkingReturns
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCarries

/-! Agreement of the holonomy in an exhaustion about any regular point. -/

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
theorem aligned_turns (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus) (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h₁ i (he j) (z j)) L p)
    (s : MulAut β) (κ : Raw → Raw)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (D : I → ReferencePants (R₀) (P₀) g) (F : ∀ j, ClassicalFNCoordinates (D j) 0)
    (a : I → J₀)
    (hl : Tendsto (fun j => cuff (D j) (a j) (toMarkedClass (κ (r j)))) L (𝓝 0))
    (v : I → Raw) (t : I → ℝ)
    (hv : ∀ᶠ j in L, toMarkedClass (κ (v j)) =
      waistTurn (F j) (a j) (t j) (toMarkedClass (κ (r j)))) :
    ∃ k : I → PSL2, Carries h₁ l r z v k := by
  apply carries_uniform h₁ i l u hx hu r he (Nat.succ_pos _) z hp ho hc
  intro B
  filter_upwards [hv,shrinking_returns h i l u hx hu r he z hp hc s κ hk D F a hl
    (max B 0)] with j hj h₀
  obtain ⟨k,_,hH⟩ := h₀ (v j) (t j) hj
  refine ⟨k,fun b hb => hH b (z j) (mem_closedBall_self (le_max_right _ _)) ?_⟩
  exact mem_closedBall.mpr ((dist_comm _ _).trans_le (le_max_of_le_left hb))

include hx hu in
theorem carries_loops (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus) (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h₁ i (he j) (z j)) L p)
    (v : I → Raw) (k : I → PSL2) (hk : Carries h₁ l r z v k) :
    ∃ B > 0, ∀ᶠ j in L, ∃ a b : β, ¬ Commute a b ∧
      dist (k j • z j) ((v j).val.hom a • k j • z j) ≤ B ∧
      dist (k j • z j) ((v j).val.hom b • k j • z j) ≤ B := by
  obtain ⟨B,hB,hd⟩ := ordinary_returns h₁ i l u hx hu r he (Nat.succ_pos _) z hp ho hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hd,carries_distance h₁ l r z v k hk B] with j hj ha
  obtain ⟨a,b,hab,h₁',h₂'⟩ := hj
  exact ⟨a,b,hab,(ha a h₁').trans_le h₁',(ha b h₂').trans_le h₂'⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
