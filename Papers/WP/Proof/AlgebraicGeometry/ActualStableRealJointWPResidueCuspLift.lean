import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueActualDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCusp

/-! Logarithmic lifts at the four actual marks with their prescribed monodromy. -/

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

open Forget Forget.Descent Forget.Fibre
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
variable (D : Disk ((domains h₄).curve i (c₀ x)).prestable.projection) (t : Fin 4)

theorem MarkedFlow.cusp_lift (ht : D.point 0 = (Y₀ x).prestable.marks t) :
    ∃ (b : ℂ → ℂ) (T : SL₂) (τ : ℂ → ℍ) (R C : ℝ), 1 < C ∧
      ∀ v : ℂ, v.re < R →
        AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization h₄ D (Complex.exp v) ∧
        b (v + p₀) = flow.deck ((P₄).generator t) (b v) ∧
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

theorem MarkedFlow.system_lift (S : Forget.Fibre.System (Drop.forget h₄) (Y₀ x)) (j : Fin 4) :
    ∃ (a : Fin S.size) (g : W₄) (R : ℝ) (b : ℂ → ℂ),
      (S.disk a).point 0 = (Y₀ x).prestable.marks j ∧ IsConj g ((P₄).generator j) ∧
      ∀ v : ℂ, v.re < R → ContinuousAt b v ∧ b v ∈ 𝔻₀ ∧
        flow.projection (b v) = parametrization h₄ (S.disk a) (Complex.exp v) ∧
        b (v + p₀) = flow.deck g (b v) := by
  obtain ⟨a,ha,_⟩ := S.centre j
  obtain ⟨b,T,τ,R,C,hC,hb⟩ := flow.cusp_lift (S.disk a) j ha
  refine ⟨a,_,R,b,ha,IsConj.refl _,fun v hv => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄',_⟩ := hb v hv
  exact ⟨h₁.continuousAt,h₂,h₃,h₄'⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
