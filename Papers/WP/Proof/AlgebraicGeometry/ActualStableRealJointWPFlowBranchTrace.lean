import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDeck

/-! Equality of the trace density for any two lifts of the same chart. -/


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

variable {α β : ℂ → ℂ}

theorem MarkedFlow.Z_branch (h : MarkedFlow.Control hr i flow)
    (ha : AnalyticAt ℂ α z) (ha' : α z ∈ 𝔻₀)
    (hb : AnalyticAt ℂ β z) (hb' : β z ∈ 𝔻₀)
    (he : flow.projection ∘ β =ᶠ[𝓝 z] flow.projection ∘ α) (v u : V) :
    traceWedge (fderiv ℝ (flow.Z h v ∘ β) z) (fderiv ℝ (flow.Z h u ∘ β) z) =
    traceWedge (fderiv ℝ (flow.Z h v ∘ α) z) (fderiv ℝ (flow.Z h u ∘ α) z) := by
  obtain ⟨g,hg'⟩ := (flow.projection_eq _ hb').mp he.self_of_nhds.symm
  have hc : Tendsto (flow.deck g ∘ α) (𝓝 z) (𝓝 (β z)) := by
    rw [← hg']; exact ((flow.deck_smooth g ha').continuousAt.comp ha.continuousAt).tendsto
  obtain ⟨r,hr',hi⟩ := flow.projection_inj hb'
  have hg : ∀ᶠ y in 𝓝 z, β y = flow.deck g (α y) := by
    filter_upwards [he, hb.continuousAt.eventually (ball_mem_nhds _ hr'),
      hc.eventually (ball_mem_nhds _ hr')] with y hy hv hv'
    exact hi hv hv' (hy.trans (flow.deck_proj _ _).symm)
  let A := (Goldman.act ((flow.f x).val.hom g)).toContinuousLinearMap
  have hd (s : V) (d : ℂ) : fderiv ℝ (flow.Z h s ∘ β) z d =
      act ((flow.f x).val.hom g) (fderiv ℝ (flow.Z h s ∘ α) z d) := by
    have h₁ := ha.continuousAt.eventually (isOpen_ball.eventually_mem ha')
    have hu : DifferentiableAt ℝ (flow.Z h s ∘ α) z :=
      (((flow.Z_smooth h s).contDiffAt (isOpen_ball.mem_nhds ha')).differentiableAt
        (by simp)).comp z (ha.differentiableAt.restrictScalars ℝ)
    have hq : HasFDerivAt (flow.Z h s ∘ β) (A.comp (fderiv ℝ (flow.Z h s ∘ α) z)) z := by
      apply ((A.hasFDerivAt.comp z hu.hasFDerivAt).const_add (velocity flow.regular s g))
        |>.congr_of_eventuallyEq
      filter_upwards [h₁, hg] with y hy he'
      change flow.Z h s (β y) = _
      rw [he']
      exact flow.Z_deck h s g hy
    rw [hq.fderiv]
    rfl
  rw [traceWedge, hd, hd, hd, hd, trace_act, trace_act]
  rfl



end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
