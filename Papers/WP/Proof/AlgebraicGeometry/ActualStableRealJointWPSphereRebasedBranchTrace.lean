import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafQuadraticBound

/-! Independence of the trace wedge under arbitrary branches of the marked covering. -/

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
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable {i : Index (families h₄)}
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

open scoped Matrix.Norms.Elementwise
local notation "W₄" => Deck (Subtype.val (R₄))
variable {x : V} [Smooth ((domains h₄).curve i (c₀ x)).prestable.projection]
variable (flow : MarkedFlow i x)

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "J₄" => Hermitian.J (WP.dimension 0 4)

variable {a b : ℂ → ℂ} {z : ℂ}

theorem MarkedFlow.Z_branch (h : MarkedFlow.Control i flow)
    (ha : AnalyticAt ℂ a z) (ha' : a z ∈ 𝔻₀)
    (hb : AnalyticAt ℂ b z) (hb' : b z ∈ 𝔻₀)
    (he : flow.projection ∘ b =ᶠ[𝓝 z] flow.projection ∘ a) (v u : V) :
    traceWedge (fderiv ℝ (flow.Z h v ∘ b) z) (fderiv ℝ (flow.Z h u ∘ b) z) =
    traceWedge (fderiv ℝ (flow.Z h v ∘ a) z) (fderiv ℝ (flow.Z h u ∘ a) z) := by
  have hp (y w) (heq : flow.projection y = flow.projection w) :
      flow.affineDisk y = flow.affineDisk w := by
    apply loc_injective h₄ (Y₀ x) false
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

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
