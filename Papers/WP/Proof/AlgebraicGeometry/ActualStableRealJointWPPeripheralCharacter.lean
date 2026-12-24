import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralPoleCharacter

/-! The real characters that separate any two labelled peripheral ends. -/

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
variable (i : Index (families h₄))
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

theorem MarkedFlow.peripheral_character
    (hLift : ∀ t : Fin 4, ∃ (a : Fin S.size) (g : W₄) (R : ℝ) (b : ℂ → ℂ),
      (S.disk a).point 0 = (Y₀ x).prestable.marks t ∧ IsConj g ((P₄).generator t) ∧
      ∀ v : ℂ, v.re < R → ContinuousAt b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization h₄ (C := (Y₀ x)) (S.disk a) (Complex.exp v) ∧
        b (v + τ) = flow.deck g (b v))
    (t j : Fin 4) :
    ∃ χ : W₄ → ℝ, (∀ a b, χ (a * b) = χ a + χ b) ∧ ∀ k,
      χ ((P₄).generator k) = (if t = k then 1 else 0) - (if j = k then 1 else 0) := by
  have h (l : Fin 4) : ∃ f : W₄ → ℝ, (∀ a b, f (a * b) = f a + f b) ∧ ∀ k,
      f ((P₄).generator k) = (if l = k then 1 else 0) - (if ∞₄ = k then 1 else 0) := by
    by_cases hl : l = ∞₄
    · subst l
      exact ⟨fun _ => 0, fun _ _ => (zero_add _).symm, fun _ => (sub_self _).symm⟩
    obtain ⟨p, hm, hp⟩ := flow.pole_character S hLift l hl
    refine ⟨fun a => (p a).im / (2 * π), ?_, ?_⟩
    · intro a b
      dsimp only
      rw [hm, Complex.add_im, add_div]
    intro k
    dsimp only
    rw [hp, ← mul_assoc, Complex.mul_I_im]
    have he : ((poleOrder l k : ℂ) * (2 * ↑π)).re / (2 * π) = (poleOrder l k : ℝ) := by
      simp [mul_div_cancel_right₀, Real.pi_ne_zero]
    rw [he, poleOrder]
    push_cast
    rfl
  obtain ⟨f, hf, ht⟩ := h t
  obtain ⟨g, hg, hj⟩ := h j
  refine ⟨fun a => f a - g a, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [hf, hg]
    ring
  intro k
  dsimp only
  rw [ht, hj]
  ring

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
