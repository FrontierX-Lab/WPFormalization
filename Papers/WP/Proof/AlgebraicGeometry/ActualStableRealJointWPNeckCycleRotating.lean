import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePlot

/-! A short waist gives moving coordinates differentiable in all parameters. -/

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


theorem plot_turn (hstable : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {m : E → X₀} (hm : MarkedPlot hr m x) {a : E → ℝ} (ha : ContDiffAt ℝ 1 a x)
    (b : B₁) {D : Pants} (B : ClassicalFNCoordinates D 0) {j : Fin (WP.dimension g (n + 1))}
    (hj : BasedWaist D j 0 t.succ)
    (hl : cuff D j (move (P₁) 0 C₁ b ((T₁ t) (a x) (m x))) < turnRadius) :
    ContDiffAt ℝ 1 (fun z =>
      ((intrinsicFN B).chart (move (P₁) 0 C₁ b ((T₁ t) (a z) (m z)))).val) x := by
  let q := fun z => move (P₁) 0 C₁ b (m z)
  let r := fun z => (T₁ t) (a z) (q z)
  have ht := (Fin.succ_ne_zero t).symm
  rw [pairTurn_marking h₁ hstable ht] at hl
  have hu : cuff D j (q x) < turnRadius := by
    have he : q x = (T₁ t) (-(a x)) (r x) := by
      unfold r
      rw [← pairTurn_add h₁ hstable ht,add_neg_cancel,pairTurn_zero h₁ hstable ht]
    rw [he,pairTurn_eq h₁ hstable B hj (r x) hl,waistTurn_cuff]
    exact hl
  have hs : ContDiffAt ℝ 1 (fun z => ((intrinsicFN B).chart (q z)).val) x := hm.2 B b
  have hw : ContDiffAt ℝ 1 (cuff D j ∘ q) x := by
    have := contDiffAt_pi.mp hs.fst j
    simpa only [Function.comp_def,chart_length] using this
  have hc : ContDiffAt ℝ 1
      (fun z => ((intrinsicFN B).chart (waistTurn (intrinsicFN B) j (a z) (q z))).val) x := by
    simp_rw [waistTurn_chart]
    refine hs.fst.prodMk (contDiffAt_pi.mpr fun k => ?_)
    refine (contDiffAt_pi.mp hs.snd k).add ?_
    by_cases h : k = j
    · simp only [ite_eq_left h]
      exact ha.mul hw
    simp only [ite_eq_right h]
    exact contDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually (gt_mem_nhds hu)] with z hz
  rw [pairTurn_marking h₁ hstable ht,pairTurn_eq h₁ hstable (intrinsicFN B) hj _ hz]

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
