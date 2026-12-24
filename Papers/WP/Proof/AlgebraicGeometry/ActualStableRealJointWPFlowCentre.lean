import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCuspLift

/-! Rigidity of the reference fibre and base value of any developing germ. -/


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

theorem MarkedFlow.base_matrix :
    ∃ A : SL₂, ∀ z, flow.U x (flow.F.symm z) = A • z := by
  obtain ⟨_,J,_,hJ,he⟩ := flow.target.self_of_nhds
  have hi : ∀ p, J p = p := fun p => above_inj ((he p).trans (flow.central p))
  obtain ⟨a,ha⟩ := common_psl flow.r (flow.anchor.trans J) flow.anchor (flow.U x) flow.F
    (Homeomorph.refl _) flow.base flow.contracts hJ.2 flow.source.2 (fun z => hi _)
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective a⁻¹
  refine ⟨A, fun z => ?_⟩
  have hh : z = a • flow.U x (flow.F.symm z) :=
    (flow.F.apply_symm_apply _).symm.trans (ha _)
  change _ = (QuotientGroup.mk A : PSL2) • z
  rw [hA, hh, inv_smul_smul, ← hh]

theorem MarkedFlow.branch_centre :
    ∃ A : SL₂, ∀ {w z : ℂ} {B : Y × ℂ → place} {t : place → Y × ℂ} {a : Y × ℂ → ℂ},
      flow.Reads w z B t a →
        flow.branch a (a₀,z) = ↑(A • diskLift flow.b.toSL2R w) := by
  obtain ⟨A,ha⟩ := flow.base_matrix
  refine ⟨A, fun {w z B t a} h => ?_⟩
  rw [branch, transit, ContinuousLinearEquiv.symm_apply_apply, h.1.1, ha]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
