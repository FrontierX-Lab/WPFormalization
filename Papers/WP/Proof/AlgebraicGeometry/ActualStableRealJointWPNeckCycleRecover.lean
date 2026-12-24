import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePlot

/-! Recover a chosen continuous lift by a single marking change. -/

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


theorem recover_lift (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {m : E → X₀} (hm : MarkedPlot hr m x) {a : E → ℝ} (ha : ContDiffAt ℝ 1 a x)
    (l : E → X₀) (hl : ContinuousAt l x)
    (he : ∀ᶠ z in 𝓝 x, π₀ ((T₁ t) (a z) (m z)) = π₀ (l z))
    (hs : pairMoment 0 t.succ (π₀ (l x)) < turnRadius ^ 2 / 2) :
    ∃ b : B₁, ∀ᶠ z in 𝓝 x, l z = move (P₁) 0 C₁ b ((T₁ t) (a z) (m z)) := by
  let r := fun z => (T₁ t) (a z) (m z)
  have ht := (Fin.succ_ne_zero t).symm
  have h : pairMoment 0 t.succ (π₀ (m x)) < turnRadius ^ 2 / 2 := by
    rw [← he.self_of_nhds,pairTurn_moment h₁ hstable ht] at hs
    exact hs
  have hc : ContinuousAt r x :=
    (active_joint hr hstable t _ h (a x)).comp (f := fun z => (m z,a z))
      (hm.1.prodMk_nhds ha.continuousAt)
  obtain ⟨b,hb⟩ := ((C₁).orbit_fibres (r x) (l x)).mp he.self_of_nhds
  obtain ⟨e,hy,he'⟩ := (marked_cover hr t).isLocalHomeomorphOn (l x) hs
  change move (P₁) 0 C₁ b (r x) = l x at hb
  have h' : move (P₁) 0 C₁ b (r x) ∈ e.source := hb.symm ▸ hy
  have hc' : ContinuousAt (move (P₁) 0 C₁ b ∘ r) x :=
    ((C₁).continuous b).continuousAt.comp hc
  refine ⟨b,?_⟩
  filter_upwards [he,hl (e.open_source.mem_nhds hy),hc' (e.open_source.mem_nhds h')]
    with z hz h₁' h₂
  apply e.injOn h₁' h₂
  rw [← he']
  exact hz.symm.trans (((C₁).orbit_fibres _ _).mpr ⟨b,rfl⟩)

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
