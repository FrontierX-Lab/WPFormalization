import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspHeight

/-! Logarithmic cusp lifts for the common projection. -/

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

open Forget Forget.Descent Forget.Fibre
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
variable (D : Disk ((domains hₙ).curve i
  (complexify (WP.dimension 0 n) x)).prestable.projection) (t : Fin n)

theorem MarkedFlow.cusp_lift (ht : D.point 0 = (Y₀ x).prestable.marks t) :
    ∃ (b : ℂ → ℂ) (T : SL₂) (τ : ℂ → ℍ) (R C : ℝ), 1 < C ∧
      ∀ v : ℂ, v.re < R →
        AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization hₙ D (Complex.exp v) ∧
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

theorem MarkedFlow.system_lift (S : Forget.Fibre.System (Drop.forget hₙ) (Y₀ x)) (j : Fin n) :
    ∃ (a : Fin S.size) (g : Wₙ) (R : ℝ) (b : ℂ → ℂ),
      (S.disk a).point 0 = (Y₀ x).prestable.marks j ∧ IsConj g ((Pₙ).generator j) ∧
      ∀ v : ℂ, v.re < R → ContinuousAt b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization hₙ (S.disk a) (Complex.exp v) ∧
        b (v + p₀) = flow.deck g (b v) := by
  obtain ⟨a,ha,_⟩ := S.centre j
  obtain ⟨b,T,τ,R,C,hC,hb⟩ := flow.cusp_lift (S.disk a) j ha
  refine ⟨a,_,R,b,ha,IsConj.refl _,fun v hv => ?_⟩
  obtain ⟨h₁,h₂,h₃,hₙ',_⟩ := hb v hv
  exact ⟨h₁.continuousAt,h₂,h₃,hₙ'⟩


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
