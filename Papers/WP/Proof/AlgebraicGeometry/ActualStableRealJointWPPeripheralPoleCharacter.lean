import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralPole
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralLogJump

/-! Evaluate the disk character on an actual positive peripheral lift. -/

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

variable (S : Forget.Fibre.System (Drop.forget h₄) ((domains h₄).curve i (c₀ x)))

local notation "∞₄" => three h₄ 2

theorem MarkedFlow.pole_character
    (hLift : ∀ t : Fin 4, ∃ (a : Fin S.size) (g : W₄) (R : ℝ) (b : ℂ → ℂ),
      (S.disk a).point 0 = (Y₀ x).prestable.marks t ∧ IsConj g ((P₄).generator t) ∧
      ∀ v : ℂ, v.re < R → ContinuousAt b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization h₄ (C := (Y₀ x)) (S.disk a) (Complex.exp v) ∧
        b (v + τ) = flow.deck g (b v))
    (t : Fin 4) (ht : t ≠ ∞₄) :
    ∃ p : W₄ → ℂ, (∀ a b, p (a * b) = p a + p b) ∧
      ∀ k, p ((P₄).generator k) = (poleOrder t k : ℂ) * τ := by
  obtain ⟨a, ha'⟩ := finite_mark h₄ (Y₀ x) t ht
  have ha := (mark_value h₄ (Y₀ x) t a).mp ha'
  obtain ⟨L, p, hL, he, hp, hm⟩ := flow.affine_log a t ha
  refine ⟨p, hm, ?_⟩
  intro k
  obtain ⟨l, g, R, b, hk, hg, hb⟩ := hLift k
  obtain ⟨u, hu, hv⟩ := pole_limit (D := S.disk l) hk ht ha
  obtain ⟨v, h₀, hj⟩ := logarithmic_jump (H := L ∘ b) (R := R) (m := poleOrder t k)
    hu hv (by
      intro z hz
      obtain ⟨hc, hd, ht', _⟩ := hb z hz
      refine ⟨(hL.continuousAt (isOpen_ball.mem_nhds hd)).comp hc, ?_⟩
      rw [Function.comp_apply, he _ hd, ← ht', ← flow.affine_projection, read_loc])
  rw [Function.comp_apply, Function.comp_apply, (hb v h₀).2.2.2,
    hp _ _ (hb v h₀).2.1, add_sub_cancel_left] at hj
  obtain ⟨d, hd⟩ := isConj_iff.mp hg
  have hi : p 1 = 0 := by
    have h := hm 1 1
    rw [one_mul] at h
    exact (add_left_cancel (a := p 1) (h.symm.trans (add_zero _).symm))
  have hn := hm d d⁻¹
  rw [mul_inv_cancel, hi] at hn
  rw [← hd, hm, hm, hj]
  linear_combination -hn

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
