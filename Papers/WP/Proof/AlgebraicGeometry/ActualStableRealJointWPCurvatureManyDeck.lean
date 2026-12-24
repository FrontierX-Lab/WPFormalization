import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBase

/-! Freeness and smoothness of the actual action for every marked sphere. -/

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

variable {n : ℕ} {hr : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hr
local notation "Pₙ" => actualWPPeripheral 0 n hr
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
    [Smooth ((domains hr).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville


theorem MarkedFlow.deck_smooth (a : Wₙ) {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContDiffAt ℝ ∞ (flow.deck a) z := by
  have hh (b : PSL2) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℍ => b • w) := by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective b
    exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  have hd := (diskRead_smooth flow.b.toSL2R⁻¹ _).comp z
    (((hh (flow.r.val.hom a)) _).comp z (diskLift_smooth flow.b.toSL2R hz))
  exact (contMDiffAt_iff_contDiffAt.mp hd).restrict_scalars ℝ

theorem MarkedFlow.deck_free (z : ℂ) : Function.Injective (fun a => flow.deck a z) := by
  let Γ := Deck (Subtype.val (Rₙ))
  let : DiscreteTopology Γ := (Rₙ).val.property.1
  let : IsCancelSMul Γ ℍ :=
    WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ fun a ha => by
      obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
      exact (Rₙ).val.property.2 a n hn he
  intro a b he
  let w := flow.F.symm (diskLift flow.b.toSL2R z)
  have hs : (a : PSL2) • w = (b : PSL2) • w :=
    (flow.reference_deck a z).symm.trans ((congrArg
      (fun u => flow.F.symm (diskLift flow.b.toSL2R u)) he).trans (flow.reference_deck b z))
  exact IsCancelSMul.right_cancel (a : Γ) b w hs

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
