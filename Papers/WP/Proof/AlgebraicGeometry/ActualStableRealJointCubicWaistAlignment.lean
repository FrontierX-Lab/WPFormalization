import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCentre

/-! A pointed automorphism compares the developed fibre with the chosen uniformization. -/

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



open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
local notation "Gₓ" => BorderedWP.markedImage (flow.f x)
local notation "Δₓ" => linearGroup Gₓ
local notation "pₓ" => OrbitSurface.projection Δₓ

set_option maxHeartbeats 1500000 in
-- The central fibre is expressed using both its reference and its actual analytic marking.
theorem MarkedFlow.waist_alignment :
    ∃ (e : UniformizedBy hr (Y₀ x) (flow.f x))
      (T : CompleteSurface Gₓ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface Gₓ),
      (∀ j, T (markedCentre (flow.f x) j) = markedCentre (flow.f x) j) ∧
      ∀ z, e.choose.symm (T (oldPoint Δₓ (pₓ z))) =
        flow.anchor (π₀ ((flow.U x).symm z)) := by
  obtain ⟨_,J,e,hJ,he⟩ := flow.target.self_of_nhds
  have hi : ∀ p, J p = p := fun p => above_inj ((he p).trans (flow.central p))
  obtain ⟨A,hA⟩ := flow.base_matrix
  have hf (z : ℍ) : flow.U x z = A • flow.F z := by
    simpa using hA (flow.F z)
  have hc : ContractsEnds (flow.U x) (linearGroup (Rₙ).val) := by
    intro c ε hε
    obtain ⟨r,hr',hs⟩ := flow.contracts c ε hε
    refine ⟨r,hr',fun z hz => ?_⟩
    rw [hf,hf,(isometry_smul ℍ A).dist_eq]
    exact hs z hz
  let _ := analytic_manifold hr (Y₀ x)
  obtain ⟨K,hK,hp⟩ := waist_filling (flow.f x) (flow.anchor.trans J) (flow.U x)
    flow.equiv.self_of_nhds hc hJ.2
  refine ⟨e,K.symm.trans e.choose,fun j => ?_,fun z => ?_⟩
  · change e.choose (K.symm (markedCentre (flow.f x) j)) = _
    have hm := hK j
    rw [hJ.1] at hm
    rw [← hm,K.symm_apply_apply,e.choose_spec]
    exact hm.symm
  · change e.choose.symm (e.choose (K.symm (oldPoint Δₓ (pₓ z)))) = _
    rw [e.choose.symm_apply_apply,hp]
    exact hi _

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
