import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleMoving

/-! Local physical coordinates using a short separating waist. -/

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


theorem moving_coordinates (hstable : 2 < 2 * g + (n + 1 - 2))
    {Y : Type} [TopologicalSpace Y] (t : Fin n) (p : Y → N₀)
    {y : Y} (hp : ∀ᶠ z in 𝓝 y, ContinuousAt p z ∧
      pairMoment 0 t.succ (p z) < turnRadius ^ 2 / 2) :
    ∃ c : Y → (Fin (WP.dimension g (n + 1)) → ℝ) × (Fin (WP.dimension g (n + 1)) → ℝ),
      (∀ᶠ z in 𝓝 y, ContinuousAt c z ∧ MovingRegular hr t p c z) ∧
      ∃ U ∈ 𝓝 y, ∀ u ∈ U, ∀ v ∈ U, c u = c v → p u = p v := by
  obtain ⟨r,hr'⟩ := Quot.exists_rep (p y)
  let m : X₀ := toMarkedClass r
  change π₀ m = p y at hr'
  have ha : pairMoment 0 t.succ (π₀ m) < turnRadius ^ 2 / 2 :=
    hr'.symm ▸ hp.self_of_nhds.2
  obtain ⟨D,B,j,hj,hc,hu⟩ := active_model h₁ hstable (Fin.succ_ne_zero t).symm m ha
  obtain ⟨e,hy,he⟩ := (marked_cover hr t).isLocalHomeomorphOn m ha
  let l := e.symm ∘ p
  have hm : p y ∈ e.target := by rw [← hr',he]; exact e.map_source hy
  have hh : ∀ᶠ z in 𝓝 y, p z ∈ e.target := hp.self_of_nhds.1.eventually
    (e.open_target.eventually_mem hm)
  have hl (z : Y) (hz : p z ∈ e.target) : π₀ (l z) = p z := by
    rw [he]
    exact e.right_inv hz
  have h₀ : l y = m := by
    unfold l
    rw [Function.comp_apply,← hr',he,e.left_inv hy]
  have hcont : ContinuousAt l y := (e.symm.continuousAt hm).comp hp.self_of_nhds.1
  rw [← h₀] at hu
  refine ⟨fun z => ((intrinsicFN B).chart (l z)).val,?_,_,hh,?_⟩
  · filter_upwards [hp,hh,hcont.eventually hu,eventually_eventually_nhds.mpr hh] with z hz h h' hv
    have hlt : ContinuousAt l z := (e.symm.continuousAt h).comp hz.1
    exact ⟨continuous_subtype_val.continuousAt.comp
      ((intrinsicFN B).chart.continuous.continuousAt.comp hlt),
      moving_lift hr hstable t p l hlt (hv.mono hl) hz.2 B hj h'.2.1⟩
  intro u hu' v hv' huv
  have ht := (intrinsicFN B).chart.injective (Subtype.ext huv)
  rw [← hl u hu',← hl v hv',ht]

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
