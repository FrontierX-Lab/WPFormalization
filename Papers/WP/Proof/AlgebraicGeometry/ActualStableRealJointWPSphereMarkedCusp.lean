import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspEnds

/-! A positive logarithmic chart for the moving four-marked sphere. -/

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


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open Function.Periodic
local notation "U₀" => genusZero_uniformizes h₄
local notation "Γ₄" => linearGroup (Subtype.val (R₄))
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₀) (Y₀ x))))
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ₀)

theorem MarkedFlow.cusp (D : Disk ((domains h₄).curve i (c₀ x)).prestable.projection)
    (t : Fin 4) (ht : D.point 0 = (Y₀ x).prestable.marks t) :
    ∃ (Q : ℂ → ℂ) (L : ℝ) (T : SL₂), CuspCoordinate Q 0 ∧ 0 < L ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ v : ℍ, qParam L v = Q w →
        flow.projection (diskRead flow.b.toSL2R⁻¹ (T • v)) = parametrization h₄ D w) ∧
      ∀ v : ℍ, T • (L +ᵥ v) = flow.r.val.hom ((P₄).generator t) • T • v := by
  obtain ⟨K,hK,hJ⟩ := projected_filling flow.r flow.anchor flow.F flow.base flow.contracts
    flow.source.2
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.pos
  have he : (K ∘ parametrization h₄ D) 0 = markedCentre flow.r t := by
    rw [Function.comp_apply,← hK,flow.source.1]
    exact congrArg K (Surface.ext ((param_point h₄ D h₀).trans ht))
  obtain ⟨Q,L,T,hQ,hL,h,hT⟩ := CuspLoop.marked_period flow.r (F₄)
    (actualWPPeripheral_positive 0 4 h₄) t (uniformized_disk h₄ K D h₀) he
  refine ⟨Q,L,T,hQ,hL,?_,hT⟩
  filter_upwards [h] with w hw v hv
  apply K.injective
  have hr : diskLift flow.b.toSL2R (diskRead flow.b.toSL2R⁻¹ (T • v)) = T • v := by
    simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹ (T • v)
  rw [MarkedFlow.projection,hr]
  have hq := hJ (flow.F.symm (T • v))
  rw [flow.F.apply_symm_apply] at hq
  exact hq.trans (hw v hv).symm

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
