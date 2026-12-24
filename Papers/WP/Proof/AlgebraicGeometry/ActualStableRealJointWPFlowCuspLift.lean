import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspHeight

/-! Actual developing lifts and height estimates in the cusp strip. -/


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
open Forget Forget.Descent Forget.Fibre
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
variable (D : Disk ((domains hr).curve i
  (complexify (WP.dimension g n) x)).prestable.projection) (t : Fin n)

theorem MarkedFlow.cusp_lift (ht : D.point 0 = (Y₀ x).prestable.marks t) :
    ∃ (b : ℂ → ℂ) (T : SL₂) (τ : ℂ → ℍ) (R C : ℝ), 1 < C ∧
      ∀ v : ℂ, v.re < R →
        AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization hr D (Complex.exp v) ∧
        b (v + p₀) = flow.deck ((Pₙ).generator t) (b v) ∧
        diskLift flow.b.toSL2R (b v) = T • τ v ∧
        (-π ≤ v.im → v.im ≤ π → 1 ≤ (τ v).im ∧ ‖(τ v : ℂ)‖ ≤ C * (1 + |v.re|)) := by
  obtain ⟨Q,L,T,hq,hL,hp,hm⟩ := flow.cusp D t ht
  obtain ⟨A,R,C,hC,ha⟩ := cusp_tail hp hq hL
  let b := fun v => diskRead flow.b.toSL2R⁻¹ (T • cuspHeight L A v)
  refine ⟨b,T,cuspHeight L A,R,C,hC,fun v hv => ?_⟩
  obtain ⟨hr,hs,hi,he,hg⟩ := ha v hv
  have hu := zero_lt_one.trans hi
  have hl : diskLift flow.b.toSL2R (b v) = T • cuspHeight L A v := by
    simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹ (T • cuspHeight L A v)
  refine ⟨cusp_read_analytic _ _ hs hu, diskRead_mem _ _,hr _ he,?_,hl,fun h₁ h₂ =>
    ⟨?_,hg h₁ h₂⟩⟩
  · rw [MarkedFlow.deck,hl,← hm,← cuspHeight_period L A hu]
  · rw [cuspHeight,UpperHalfPlane.ofComplex_apply_of_im_pos hu]
    exact hi.le


end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
