import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOrbitLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCenteredTurn

/-! Accuracy of a regular representative near any smooth old base collision. -/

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

set_option maxHeartbeats 800000 in
-- The density controls the entire orbit even when the chosen period varies.
theorem character_tendsto (hstable : 2 < 2 * g + (n + 1 - 2))
    (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection)
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))
    (p : V → N₀) (b : V → ℝ → V)
    (hp : ∀ y ∈ U₀, ∀ (_ : Smooth (Y₁ y).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁ y) r → p y = toModuli (τ r))
    (hb : ∀ᶠ y in 𝓝 x, Smooth (Y₁ y).prestable.projection →
      b y 0 = y ∧ Continuous (b y) ∧ ∀ a,
      b y a ∈ U₀ ∧ Smooth (Y₁(b y a)).prestable.projection ∧
      ∀ m : X₀, π₀ m = p y → π₀ ((T₁ t) a m) = p (b y a))
    {I : Type*} {l : Filter I} {y : I → V} {w f : I → ℂ}
    (hy : Tendsto y l (𝓝 x))
    (hw : ∀ᶠ j in l, Smooth (Y₁(y j)).prestable.projection ∧
      ∀ d, (∀ a, ‖(sectionAt hr t).coord i ((R₀).symm (b (y j) a))‖ ≤ d) →
        ‖w j - f j‖ ≤ 2 * d) :
    Tendsto (fun j => w j - f j) l (𝓝 0) := by
  let z := fun u => (sectionAt hr t).coord i ((R₀).symm u)
  have hc : ContinuousAt z x := by
    rw [show z = (F).density i t from funext fun u =>
      congrArg ((F).density i t) ((R₀).apply_symm_apply u)]
    exact ((F).analytic_density i t x hx).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ∀ᶠ u in 𝓝 x, ‖z u‖ ≤ ε / 3 := by
    filter_upwards [hc.eventually (ball_mem_nhds _ (by positivity : 0 < ε / 3))] with u hu
    rw [show z x = 0 from hz,dist_zero_right] at hu
    exact hu.le
  have h' := orbit_collapses hr i hstable hx t hz hs s T hT ht he τ hτ p b hp hb _ h
  filter_upwards [hy.eventually h',hw] with j hj hw'
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hw'.2 (ε / 3) (hj hw'.1)) (by linarith)

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
