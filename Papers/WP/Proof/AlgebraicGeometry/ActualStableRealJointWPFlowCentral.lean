import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowArea

/-! The central slice of a moving lift is an analytic inverse of projection. -/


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

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families h)}
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow h i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface h (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := h) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains h) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains h).family i).family.prestable.curve}
  {t' : Point ((domains h).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

open Collision (stable_succ dimension_succ)
local notation "Yₛ" => Pieces.curve (domains h) i a₀
local notation "Sys" => System (Drop.forget h) (Yₛ)
variable (S : System (Drop.forget h) ((domains h).curve i (complexify (WP.dimension g n) x)))
  (k : Fin S.size)
local notation "H" => Patch.familyPoint (System.patch S k) (comparisons h)
  (And.left (MarkedFlow.valid flow))
  (dimension_succ h) (atlas h) (atlas (stable_succ h))
local notation "Q" => Patch.recover (System.patch S k) (comparisons h)
  (And.left (MarkedFlow.valid flow))
  (dimension_succ h) (atlas h) (atlas (stable_succ h))

theorem MarkedFlow.base_lift (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ha : flow.Reads w z (H) (Q) a) :
    AnalyticAt ℂ (fibreMap a (a₀,z)) z ∧ fibreMap a (a₀,z) z ∈ 𝔻₀ ∧
      ∀ᶠ u in 𝓝 z, flow.projection (a (a₀,u)) = parametrization h (S.disk k) u := by
  have hc : ContinuousAt (fibreMap a (a₀,z)) z :=
    ha.1.2.self_of_nhds.2.1.continuousAt.comp (f := fun u => (a₀,u))
      (continuousAt_const.prodMk continuousAt_id)
  have hi : ∀ᶠ u in 𝓝 z, (H) (a₀,u) = above₀ (flow.projection (a (a₀,u))) :=
    (flow.reads_near ha).mono fun _ h' => flow.anchor_base h'.1
  have hm : fibreMap a (a₀,z) z ∈ 𝔻₀ := ha.1.2.self_of_nhds.2.2.1
  obtain ⟨K,hK,hK'⟩ := plane_post (T₀ := flow.b.toSL2R) flow.valid.1 flow.source
    (F := id) hc hm (genuine flow.valid.1 S k hz).self_of_nhds hi
  refine ⟨(show AnalyticAt ℂ (K ∘ id) z from hK).congr hK'.symm, hm, ?_⟩
  filter_upwards [hi, isOpen_ball.eventually_mem hz] with u hu hu'
  exact above_inj (hu.symm.trans (through flow.valid.1 S k hu'))

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
