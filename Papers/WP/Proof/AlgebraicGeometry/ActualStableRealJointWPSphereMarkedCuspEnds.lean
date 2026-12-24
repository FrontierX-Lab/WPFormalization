import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! Every actual marked flow has the required end behaviour. -/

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

open WP.V5.Spectral.ActualCuspCountProof
local notation "L₀" => classicalLift W₄ (And.right (Subtype.property (Subtype.val (R₄))))

theorem MarkedFlow.contracts : ContractsEnds flow.F (Γ₄) := by
  obtain ⟨A,hA⟩ := flow.source.read (U₀)
  let E := flow.anchor.trans (develop h₄ (U₀) (Y₀ x)).toHomeomorph
  let H := flow.F.trans (Homeomorph.smul A)
  have h (z : ℍ) : E (π₀ z) = oldPoint (Δ₀) (π₁ (H z)) := by
    have hz := hA (flow.F z)
    rw [flow.F.symm_apply_apply] at hz
    exact hz
  have hc (c : ParabolicCuspClass (Γ₄)) :
      ∃ d, E (newPoint (Γ₄) c) = newPoint (Δ₀) d := by
    let : DiscreteTopology (L₀).group := discreteLinear (R₄).val
    let : IsCancelSMul (L₀).group ℍ := freeLinear (R₄).val
    obtain ⟨t,rfl⟩ := (peripheralCuspClassEquiv (R₄).val (L₀) (P₄)).surjective c
    refine ⟨ends ((U₀) (Y₀ x)).choose t,?_⟩
    change develop h₄ (U₀) (Y₀ x) (flow.anchor (referenceCentre (P₄) t)) =
      markedCentre ((U₀) (Y₀ x)).choose t
    rw [flow.source.1,develop_mark]
  have ht := CuspLoop.transport (Γ₄) (Δ₀) H E h hc
  intro c ε hε
  obtain ⟨r,hr,hs⟩ := ht c ε hε
  refine ⟨r,hr,fun z hz => ?_⟩
  exact ((isometry_smul ℍ A).dist_eq _ _).symm.trans_lt (hs z hz)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
