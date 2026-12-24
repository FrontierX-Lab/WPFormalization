import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedDeck
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueScalar

/-! The marked disk action is free, smooth and preserves the affine projection. -/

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


theorem MarkedFlow.deck_smooth (a : W₄) {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContDiffAt ℝ ∞ (flow.deck a) z := by
  have hh (b : PSL2) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℍ => b • w) := by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective b
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  have hd := (diskRead_smooth flow.b.toSL2R⁻¹ _).comp z
    (((hh (flow.r.val.hom a)) _).comp z (diskLift_smooth flow.b.toSL2R hz))
  exact (contMDiffAt_iff_contDiffAt.mp hd).restrict_scalars ℝ

theorem MarkedFlow.deck_free (z : ℂ) : Function.Injective (fun a => flow.deck a z) := by
  let Γ := Deck (Subtype.val (R₄))
  let : DiscreteTopology Γ := (R₄).val.property.1
  let : IsCancelSMul Γ ℍ :=
    WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ fun a ha => by
      obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
      exact (R₄).val.property.2 a n hn he
  intro a b he
  let w := flow.F.symm (diskLift flow.b.toSL2R z)
  have hs : (a : PSL2) • w = (b : PSL2) • w :=
    (flow.reference_deck a z).symm.trans ((congrArg
      (fun u => flow.F.symm (diskLift flow.b.toSL2R u)) he).trans (flow.reference_deck b z))
  exact IsCancelSMul.right_cancel (a : Γ) b w hs

theorem MarkedFlow.deck_proj (a : W₄) (z : ℂ) :
    flow.affineDisk (flow.deck a z) = flow.affineDisk z := by
  apply loc_injective h₄ (Y₀ x) false
  rw [flow.affine_point, flow.affine_point, flow.reference_deck, projection_deck]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
