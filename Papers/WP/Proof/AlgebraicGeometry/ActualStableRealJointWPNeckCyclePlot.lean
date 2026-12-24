import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleBump
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleApproximate

/-! Regular marked families retain their physical readings after a marking change. -/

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


def MarkedPlot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → X₀) (x : E) : Prop :=
  ContinuousAt m x ∧ ∀ {D : Pants} (B : ClassicalFNCoordinates D 0) (b : B₁),
    ContDiffAt ℝ 1 (fun z => ((intrinsicFN B).chart (move (P₁) 0 C₁ b (m z))).val) x

theorem represented_plot {m : Ve → X₀} {x : Ve} (hm : Represented m x) : MarkedPlot hr m x := by
  constructor
  · exact (turn_plot_regular h₁ (p := 0) (q := 0) hm).1
  intro D B b
  obtain ⟨u,hu,he⟩ := hm
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective b
  change mappingClassOf (P₁) M₁ a = b at ha
  subst b
  have h : Represented (move (P₁) 0 C₁ (mappingClassOf (P₁) M₁ a) ∘ m) x := by
    refine ⟨fun z => ⟨precompose (P₁) 0 a (u z),(C₁).admissible a (u z)⟩,
      fun w => hu (a.val.symm w),?_⟩
    filter_upwards [he] with z hz
    rw [Function.comp_apply,← hz]
    exact ((C₁).on_representatives _ _).symm
  exact intrinsic_smooth B h

theorem plot_comp {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {m : E → X₀} {f : L → E} {x : L}
    (hm : MarkedPlot hr m (f x)) (hf : ContDiffAt ℝ 1 f x) : MarkedPlot hr (m ∘ f) x :=
  ⟨hm.1.comp hf.continuousAt,fun B b => (hm.2 B b).comp x hf⟩

end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
