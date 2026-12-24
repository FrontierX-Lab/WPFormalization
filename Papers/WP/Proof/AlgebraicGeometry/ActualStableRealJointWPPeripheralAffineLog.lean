import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueDeck
import Mathlib.Analysis.Complex.BranchLogRoot

/-! The logarithm on the developing disk records real periods of the deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)

local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)


open scoped Real
local notation "τ" => (2 * ↑π * Complex.I)

theorem logarithm_ball {o : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hc : ContinuousOn f (ball o r)) (hn : ∀ w ∈ ball o r, f w ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (ball o r) ∧ ∀ z ∈ ball o r, Complex.exp (L z) = f z := by
  have hs : IsSimplyConnected (ball o r) := by
    have : ContractibleSpace (ball o r) :=
      (convex_ball o r).contractibleSpace ⟨o, mem_ball_self hr⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball o r))
  obtain ⟨L, hL, h⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_ball hc
    (fun ⟨z, hz, he⟩ => hn _ hz he)
  exact ⟨L, hL, fun _ hz => h hz⟩

theorem constant_increment {A : Set ℂ} (hA : IsPreconnected A) {F G : ℂ → ℂ}
    (hF : ContinuousOn F A) (hG : ContinuousOn G A)
    (he : ∀ z ∈ A, Complex.exp (F z) = Complex.exp (G z))
    {z y : ℂ} (hz : z ∈ A) (hy : y ∈ A) :
    F z - G z = F y - G y := by
  have h (w) (hw : w ∈ A) : Complex.exp ((F - G) w) = 1 := by
    rw [Pi.sub_apply, Complex.exp_sub, he w hw, div_self (Complex.exp_ne_zero _)]
  exact Complex.isCoveringMap_exp.constOn_of_comp hA (hF.sub hG)
    (fun p hp q hq => Subtype.ext ((h p hp).trans (h q hq).symm)) hz hy

theorem MarkedFlow.affine_log (a : ℂ) (t : Fin 4) (ht : marked h₄ t = loc h₄ (Y₀ x) false a) :
    ∃ (L : ℂ → ℂ) (p : W₄ → ℂ), ContinuousOn L 𝔻₀ ∧
      (∀ z ∈ 𝔻₀, Complex.exp (L z) = flow.affineDisk z - a) ∧
      (∀ d z, z ∈ 𝔻₀ → L (flow.deck d z) = L z + p d) ∧
      (∀ d e, p (d * e) = p d + p e) := by
  have h : ContinuousOn (fun z => flow.affineDisk z - a) 𝔻₀ := fun z hz =>
    ((flow.affine_regular hz).1.continuousAt.sub continuousAt_const).continuousWithinAt
  obtain ⟨L, hL, he⟩ := logarithm_ball one_pos h (by
    intro z _ hex
    apply flow.affine_free z t
    rw [ht, sub_eq_zero.mp hex])
  let p (d : W₄) := L (flow.deck d 0) - L 0
  have hz : (0 : ℂ) ∈ 𝔻₀ := mem_ball_self one_pos
  have hv (d : W₄) (z : ℂ) (hu : z ∈ 𝔻₀) : L (flow.deck d z) = L z + p d := by
    have hd : ContinuousOn (L ∘ flow.deck d) 𝔻₀ := hL.comp
      (fun _ h => (flow.deck_smooth d h).continuousAt.continuousWithinAt)
      (fun _ _ => flow.deck_mem _ _)
    have hm := constant_increment (convex_ball _ _).isPreconnected hd hL (by
      intro w hw
      rw [Function.comp_apply, he _ (flow.deck_mem _ _), he w hw, flow.deck_proj]) hu hz
    exact sub_eq_iff_eq_add'.mp hm
  refine ⟨L, p, hL, he, hv, ?_⟩
  intro d e
  have hm := hv (d * e) 0 hz
  rw [flow.deck_mul, hv d _ (flow.deck_mem _ _), hv e _ hz] at hm
  exact add_left_cancel (a := L 0) (by rw [← hm]; abel)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
