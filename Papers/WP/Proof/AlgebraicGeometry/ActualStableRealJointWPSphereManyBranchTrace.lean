import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureManyOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyGrowth

/-! Invariance of the trace pairing under a change of disk lift. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Many

variable {n : ℕ} {hₙ : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hₙ)}
local notation "Y₀" u:max => Pieces.curve (domains hₙ) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hₙ
local notation "Pₙ" => actualWPPeripheral 0 n hₙ
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension 0 n)}
    [Smooth ((domains hₙ).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hₙ i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension 0 n)

variable {a b : ℂ → ℂ} {z : ℂ}

theorem MarkedFlow.Z_branch (h : MarkedFlow.Control hₙ i flow)
    (ha : AnalyticAt ℂ a z) (ha' : a z ∈ 𝔻₀)
    (hb : AnalyticAt ℂ b z) (hb' : b z ∈ 𝔻₀)
    (he : flow.projection ∘ b =ᶠ[𝓝 z] flow.projection ∘ a) (v u : V) :
    traceWedge (fderiv ℝ (flow.Z h v ∘ b) z) (fderiv ℝ (flow.Z h u ∘ b) z) =
    traceWedge (fderiv ℝ (flow.Z h v ∘ a) z) (fderiv ℝ (flow.Z h u ∘ a) z) := by
  have hp (y w) (heq : flow.projection y = flow.projection w) :
      flow.affineDisk y = flow.affineDisk w := by
    apply loc_injective hₙ (Y₀ x) false
    rw [flow.affine_projection, flow.affine_projection, heq]
  obtain ⟨g, hg⟩ := flow.sheets.branch_change (v := flow.projection ∘ a)
    hp ⟨ha, ha', EventuallyEq.rfl⟩ ⟨hb, hb', he⟩
  let A := (Goldman.act ((flow.f x).val.hom g)).toContinuousLinearMap
  have hd (s : V) (d : ℂ) : fderiv ℝ (flow.Z h s ∘ b) z d =
      act ((flow.f x).val.hom g) (fderiv ℝ (flow.Z h s ∘ a) z d) := by
    have h₁ := ha.continuousAt.eventually (isOpen_ball.eventually_mem ha')
    have hu : DifferentiableAt ℝ (flow.Z h s ∘ a) z :=
      (((flow.Z_smooth h s).contDiffAt (isOpen_ball.mem_nhds ha')).differentiableAt
        (by simp)).comp z (ha.differentiableAt.restrictScalars ℝ)
    have hq : HasFDerivAt (flow.Z h s ∘ b) (A.comp (fderiv ℝ (flow.Z h s ∘ a) z)) z := by
      apply ((A.hasFDerivAt.comp z hu.hasFDerivAt).const_add (velocity flow.regular s g))
        |>.congr_of_eventuallyEq
      filter_upwards [h₁, hg] with y hy he'
      change flow.Z h s (b y) = _
      rw [he']
      exact flow.Z_deck h s g hy
    rw [hq.fderiv]
    rfl
  rw [traceWedge, hd, hd, hd, hd, trace_act, trace_act]
  rfl


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
