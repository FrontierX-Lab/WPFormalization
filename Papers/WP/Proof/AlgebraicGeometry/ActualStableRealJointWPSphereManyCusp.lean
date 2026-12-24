import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCusp

/-! Oriented cusp coordinates for each marked rational fibre. -/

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

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open Function.Periodic
local notation "U₀" => genusZero_uniformizes hₙ
local notation "Γₙ" => linearGroup (Subtype.val (Rₙ))
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₀) (Y₀ x))))
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ₀)

open WP.V5.Spectral.ActualCuspCountProof
local notation "L₀" => classicalLift Wₙ (And.right (Subtype.property (Subtype.val (Rₙ))))

theorem MarkedFlow.contracts : ContractsEnds flow.F (Γₙ) := by
  obtain ⟨A,hA⟩ := flow.source.read (U₀)
  let E := flow.anchor.trans (develop hₙ (U₀) (Y₀ x)).toHomeomorph
  let H := flow.F.trans (Homeomorph.smul A)
  have h (z : ℍ) : E (π₀ z) = oldPoint (Δ₀) (π₁ (H z)) := by
    have hz := hA (flow.F z)
    rw [flow.F.symm_apply_apply] at hz
    exact hz
  have hc (c : ParabolicCuspClass (Γₙ)) :
      ∃ d, E (newPoint (Γₙ) c) = newPoint (Δ₀) d := by
    let : DiscreteTopology (L₀).group := discreteLinear (Rₙ).val
    let : IsCancelSMul (L₀).group ℍ := freeLinear (Rₙ).val
    obtain ⟨t,rfl⟩ := (peripheralCuspClassEquiv (Rₙ).val (L₀) (Pₙ)).surjective c
    refine ⟨ends ((U₀) (Y₀ x)).choose t,?_⟩
    change develop hₙ (U₀) (Y₀ x) (flow.anchor (referenceCentre (Pₙ) t)) =
      markedCentre ((U₀) (Y₀ x)).choose t
    rw [flow.source.1,develop_mark]
  have ht := CuspLoop.transport (Γₙ) (Δ₀) H E h hc
  intro c ε hε
  obtain ⟨r,hr,hs⟩ := ht c ε hε
  refine ⟨r,hr,fun z hz => ?_⟩
  exact ((isometry_smul ℍ A).dist_eq _ _).symm.trans_lt (hs z hz)


local notation "Fₙ" => actualWPStableFN 0 n hₙ 0 (fun _ => le_rfl)

theorem MarkedFlow.cusp (D : Disk ((domains hₙ).curve i (c₀ x)).prestable.projection)
    (t : Fin n) (ht : D.point 0 = (Y₀ x).prestable.marks t) :
    ∃ (Q : ℂ → ℂ) (L : ℝ) (T : SL₂), CuspCoordinate Q 0 ∧ 0 < L ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ v : ℍ, qParam L v = Q w →
        flow.projection (diskRead flow.b.toSL2R⁻¹ (T • v)) = parametrization hₙ D w) ∧
      ∀ v : ℍ, T • (L +ᵥ v) = flow.r.val.hom ((Pₙ).generator t) • T • v := by
  obtain ⟨K,hK,hJ⟩ := projected_filling flow.r flow.anchor flow.F flow.base flow.contracts
    flow.source.2
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.pos
  have he : (K ∘ parametrization hₙ D) 0 = markedCentre flow.r t := by
    rw [Function.comp_apply,← hK,flow.source.1]
    exact congrArg K (Surface.ext ((param_point hₙ D h₀).trans ht))
  obtain ⟨Q,L,T,hQ,hL,h,hT⟩ := CuspLoop.marked_period flow.r (Fₙ)
    (actualWPPeripheral_positive 0 n hₙ) t (uniformized_disk hₙ K D h₀) he
  refine ⟨Q,L,T,hQ,hL,?_,hT⟩
  filter_upwards [h] with w hw v hv
  apply K.injective
  have hr : diskLift flow.b.toSL2R (diskRead flow.b.toSL2R⁻¹ (T • v)) = T • v := by
    simpa only [inv_inv] using diskLift_read flow.b.toSL2R⁻¹ (T • v)
  rw [MarkedFlow.projection,hr]
  have hq := hJ (flow.F.symm (T • v))
  rw [flow.F.apply_symm_apply] at hq
  exact hq.trans (hw v hv).symm


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
