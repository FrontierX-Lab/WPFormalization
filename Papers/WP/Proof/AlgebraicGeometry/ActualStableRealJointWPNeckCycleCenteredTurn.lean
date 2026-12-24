import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCenteredVariable

/-! The section norm controls approximation along each lifted circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge
namespace Cycles

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y
open Filling.Developing.Mirror

local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0


open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource ShortExit

local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 M₁
local notation "B₁" => MappingClass (P₁) M₁
local notation "T₁" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "Pants" => ReferencePants (R₁) (P₁) g
local notation "Ve" => RealModel (WP.dimension g (n+1))

open Physical.Holonomy Physical.Origin.Observation


set_option maxHeartbeats 1400000 in
-- The smaller neighbourhood supports a full period inside the original active chart.
theorem centered_unit_turn (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ (p : V → N₀) (b : V → ℝ → V) (B : V → ℝ) (w : V → ℂ),
      (∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection) (r : Raw),
        UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r)) ∧
      let f := fun y => unitPhase ((sectionAt hr t).coord i ((R₀).symm y)) (B y)
      ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection →
        y ∈ U₀ ∧ ContinuousAt p y ∧ pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2 ∧
        ContinuousAt B y ∧ b y 0 = y ∧ Continuous (b y) ∧ ContinuousAt f y ∧ ‖f y‖ = 1 ∧
        ContinuousAt w y ∧ RegularRead hr p w y ∧ ‖w y‖ = 1 ∧ ‖w y - f y‖ ≤ 1 / 2 ∧
        Centered (b y) (fun z => (sectionAt hr t).coord i ((R₀).symm z)) (B y) ∧
        (∀ d, (∀ a, ‖(sectionAt hr t).coord i ((R₀).symm (b y a))‖ ≤ d) →
          ‖w y - f y‖ ≤ 2 * d) ∧
        ∀ a, ContinuousAt (uncurry b) (y, a) ∧ b y a ∈ U ∧ b y a ∈ U₀ ∧
          Smooth (Y₁(b y a)).prestable.projection ∧
          (∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) a m) = p (b y a)) ∧
          (∀ d, b (b y a) d = b y (d + a)) ∧ f (b y a) = f y * wave a ∧
          w (b y a) = w y * wave a ∧ w (b y a) / f (b y a) = w y / f y := by
  refine centered_variable_turn hr i hstable hx t hz hs s T hT ht he τ hτ U hU
    (fun z => ‖(sectionAt hr t).coord i ((R₀).symm z)‖) ?_
  intro y hy hsm
  rw [show (fun z => ‖(sectionAt hr t).coord i ((R₀).symm z)‖) =
    (fun z => ‖(F).density i t z‖) from funext fun z =>
      congrArg norm (congrArg ((F).density i t) ((R₀).apply_symm_apply z))]
  rw [show (sectionAt hr t).coord i ((R₀).symm y) = (F).density i t y from
    congrArg ((F).density i t) ((R₀).apply_symm_apply y)]
  exact ⟨((F).analytic_density i t y hy).continuousAt.norm,
    norm_pos_iff.mpr (section_smooth_ne hr i hy t hsm)⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
