import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRotating
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRecover

/-! The physical regularity test with an arbitrary parameter space. -/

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


def MovingRegular {Y : Type} [TopologicalSpace Y] {L : Type} [NormedAddCommGroup L]
    [NormedSpace ℝ L] (t : Fin n) (p : Y → N₀) (f : Y → L) (y : Y) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (u : E → Y),
    u x = y → ContinuousAt u x →
    ∀ (m : E → X₀), MarkedPlot hr m x → ∀ a : E → ℝ, ContDiffAt ℝ 1 a x →
    (∀ᶠ z in 𝓝 x, π₀ ((T₁ t) (a z) (m z)) = p (u z)) →
    ContDiffAt ℝ 1 (f ∘ u) x

theorem moving_lift (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] (t : Fin n) (p : Y → N₀) {y : Y}
    (l : Y → X₀) (hl : ContinuousAt l y)
    (he : ∀ᶠ z in 𝓝 y, π₀ (l z) = p z)
    (hs : pairMoment 0 t.succ (p y) < turnRadius ^ 2 / 2)
    {D : Pants} (B : ClassicalFNCoordinates D 0) {j : Fin (WP.dimension g (n + 1))}
    (hj : BasedWaist D j 0 t.succ) (hc : cuff D j (l y) < turnRadius) :
    MovingRegular hr t p (fun z => ((intrinsicFN B).chart (l z)).val) y := by
  intro E _ _ x u hx hu m hm a ha hp
  subst y
  have he' : ∀ᶠ z in 𝓝 x, π₀ ((T₁ t) (a z) (m z)) = π₀ ((l ∘ u) z) :=
    (hp.and (hu.eventually he)).mono fun z hz => hz.1.trans hz.2.symm
  obtain ⟨b,hb⟩ := recover_lift hr hstable t hm ha (l ∘ u) (hl.comp hu) he'
    (by rw [Function.comp_apply,he.self_of_nhds]; exact hs)
  have hq := plot_turn hr hstable t hm ha b B hj (by rw [← hb.self_of_nhds]; exact hc)
  apply hq.congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  change l (u z) = _ at hz
  simp only [Function.comp_def,hz]

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
