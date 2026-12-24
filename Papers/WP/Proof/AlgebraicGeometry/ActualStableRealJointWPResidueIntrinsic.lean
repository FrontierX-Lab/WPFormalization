import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCups
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFreeSurface

/-! Read the actual cuff form as a sum of four oriented residues. -/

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

theorem MarkedFlow.intrinsic_residues (hx : x ∈ smoothOpen h₄ i) :
    let ρ := flow.f x
    let U := velocity flow.regular e₄
    let W := velocity flow.regular r₄
    ∃ (a b c d : W₄) (z : W₄ → ℝ), a * b * (c * d) = 1 ∧
      (∀ u ∈ [a, b, c, d], ForwardEnd (P₄) u) ∧ cup ρ U W = diff z ∧
      intrinsic i x ![e₄, r₄] =
        ([a, b, c, d].map fun g => residue ρ U W z (ConjClasses.mk g)).sum := by
  obtain ⟨a, b, c, d, R, he, hab, hcd, hp⟩ := four_positive_ends
  obtain ⟨⟨T⟩, _⟩ := four_deck ⟨D₄⟩
  have hU := velocity_cocycle flow.regular e₄
  have hW := velocity_cocycle flow.regular r₄
  obtain ⟨z, hz⟩ := free_primitive T _ (cup_closed hU hW)
  have ht : ∀ u ∈ ends R, Peripheral (P₄) u := fun u h' => (hp u h').peripheral
  refine ⟨a, b, c, d, z, by rw [hab, hcd, mul_inv_cancel], he ▸ hp, hz, ?_⟩
  have hr := (flow.intrinsic_jacobian hx).trans
    ((jacobian_surface (F₄) rfl flow.regular R ht).trans
      (surface_residues (g := 0) (n := 4) flow.regular R ht e₄ r₄ hz))
  rw [endClasses, he, List.map_map] at hr
  exact hr

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
