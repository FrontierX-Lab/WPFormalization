import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureManyDeck
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueScalar

/-! All lifts of a point on a marked sphere are related by a unique deck element. -/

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





open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "L" => classicalLift (Deck (Subtype.val (Rₙ)))
  (And.right (Subtype.property (Subtype.val (Rₙ))))

theorem MarkedFlow.deck_of_value {z w : ℂ} (hz : z ∈ 𝔻₀)
    (he : flow.affineDisk z = flow.affineDisk w) : ∃ a, z = flow.deck a w := by
  let Γ := linearGroup (Subtype.val (Rₙ))
  let : DiscreteTopology Γ := discreteLinear (Subtype.val (Rₙ))
  let : IsCancelSMul Γ ℍ := freeLinear (Subtype.val (Rₙ))
  have ht := (flow.affine_point w).symm.trans
    ((congrArg (loc hr (Y₀ x) false) he.symm).trans (flow.affine_point z))
  have hp := (oldPoint_isOpenEmbedding Γ).injective (flow.anchor.injective ht)
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hp
  refine ⟨(L).equivalence a, ?_⟩
  have h : diskLift flow.b.toSL2R (flow.deck ((L).equivalence a) w) =
      diskLift flow.b.toSL2R z := by
    apply flow.F.symm.injective
    rw [flow.reference_deck, lift_action]
    exact ha
  rw [← diskRead_lift flow.b.toSL2R hz, ← h, diskRead_lift _ (flow.deck_mem _ _)]

theorem MarkedFlow.sheets : Surface.Sphere.Lift.Sheets (𝔻₀) flow.deck flow.affineDisk := by
  refine ⟨isOpen_ball, fun _ hz => flow.deck_one hz, flow.deck_mul, flow.deck_mem,
    fun a _ hz => flow.deck_smooth a hz, (fun z _ => flow.deck_free z), ?_,
    fun _ hz => flow.affine_regular hz⟩
  intro z hz w _
  refine ⟨flow.deck_of_value hz, ?_⟩
  rintro ⟨a, rfl⟩
  exact flow.deck_proj a w

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
