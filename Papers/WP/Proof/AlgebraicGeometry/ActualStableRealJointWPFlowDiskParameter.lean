import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManySize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedModelGrowth

/-! A local analytic coordinate realizing the current along an arbitrary developing disk. -/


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

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


open Pieces.Moving Pieces.Moving.FibreIntegral
local notation "X" => Surface hr (Y₀ x)
local notation "a₀" => c₀ x
local notation "above₀" => Variation.above (hr := hr) (j := i) (x := a₀)
local notation "place" => Point X₀
local notation "germ" => System.FamilyGerm (P := domains hr) (j := i)
variable {z w : ℂ}
variable {B : Model (WP.dimension g n) × ℂ →
    Point ((domains hr).family i).family.prestable.curve}
  {t : Point ((domains hr).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a : Model (WP.dimension g n) × ℂ → ℂ}

variable {B' : Model (WP.dimension g n) × ℂ →
    Point ((domains hr).family i).family.prestable.curve}
  {t' : Point ((domains hr).family i).family.prestable.curve → Model (WP.dimension g n) × ℂ}
  {a' : Model (WP.dimension g n) × ℂ → ℂ} {z' : ℂ}
open Surface.Sphere

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension g n)

theorem MarkedFlow.disk_parameter (hc : MarkedFlow.Control hr i flow) {b : ℂ → ℂ}
    (hb : AnalyticAt ℂ b z) (hz : b z ∈ 𝔻₀) :
    ∃ (u : ℂ → ℂ) (L : Y × ℂ → place) (T : place → Y × ℂ) (q : Y × ℂ → ℂ),
      AnalyticAt ℂ u z ∧ flow.Reads (b z) (u z) L T q ∧ ∀ v : V,
        flow.Z hc v ∘ b =ᶠ[𝓝 z] markedCurrent Jₙ (flow.branch q) a₀ (c₀ v) ∘ u := by
  obtain ⟨k,p,hp,he⟩ := cover flow.S (flow.projection (b z))
  obtain ⟨q,hq⟩ := flow.disk_reads hc flow.S k hp hz he
  let R := diskChart hr (Y₀ x) (flow.S.disk k)
  let D := R ∘ flow.projection
  have hp' : p ∈ R.target := ball_subset_ball (flow.S.disk k).small_lt.le hp
  have hw : flow.projection (b z) ∈ R.source := he ▸ R.map_target hp'
  have hd : AnalyticAt ℂ D (b z) :=
    (plane_regular hr (Y₀ x) flow.b.toSL2R flow.source (flow.S.disk k) hz hw).1
  have hd' : D (b z) = p := by
    unfold D; rw [Function.comp_apply, ← he]; exact R.right_inv hp'
  have hh₀ : (D ∘ b) z = p := hd'
  have hh₁ := hh₀.symm ▸ hq
  refine ⟨D ∘ b, _, _, q, hd.comp hb, hh₁, ?_⟩
  have ht : Tendsto (D ∘ b) (𝓝 z) (𝓝 p) := hd' ▸ (hd.comp hb).continuousAt
  have hi : Tendsto (fun s => (a₀,(D ∘ b) s)) (𝓝 z) (𝓝 (a₀,p)) :=
    tendsto_const_nhds.prodMk_nhds ht
  obtain ⟨r,hr',hj⟩ := flow.projection_inj hz
  have ha : Tendsto (fun s => q (a₀,(D ∘ b) s)) (𝓝 z) (𝓝 (b z)) := by
    have hh := hq.1.2.self_of_nhds.2.1.continuousAt.tendsto.comp hi
    rwa [hq.1.1] at hh
  intro v
  filter_upwards [ht.eventually (flow.reads_near hq),ht.eventually (isOpen_ball.eventually_mem hp),
    ha.eventually (ball_mem_nhds _ hr'),hb.continuousAt.eventually (ball_mem_nhds _ hr'),
    hb.continuousAt.eventually ((flow.projection_smooth hz).continuousAt.eventually
      (R.open_source.eventually_mem hw))] with s hs hp₀ hu hv hw'
  have h₀ := above_inj ((flow.anchor_base hs.1).symm.trans
    ((through flow.valid.1 flow.S k hp₀).trans (congrArg above₀ (R.left_inv hw'))))
  exact (congrArg (flow.Z hc v) (hj hu hv h₀).symm).trans (flow.Z_at hc v hs)

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
