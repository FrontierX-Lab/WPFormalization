import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueDeck

/-! The fibres of the true affine projection are precisely the marked orbits. -/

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


open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "L" => classicalLift (Deck (Subtype.val (R₄)))
  (And.right (Subtype.property (Subtype.val (R₄))))

theorem MarkedFlow.deck_of_value {z w : ℂ} (hz : z ∈ 𝔻₀)
    (he : flow.affineDisk z = flow.affineDisk w) : ∃ a, z = flow.deck a w := by
  let Γ := linearGroup (Subtype.val (R₄))
  let : DiscreteTopology Γ := discreteLinear (Subtype.val (R₄))
  let : IsCancelSMul Γ ℍ := freeLinear (Subtype.val (R₄))
  have ht := (flow.affine_point w).symm.trans
    ((congrArg (loc h₄ (Y₀ x) false) he.symm).trans (flow.affine_point z))
  have hp := (oldPoint_isOpenEmbedding Γ).injective (flow.anchor.injective ht)
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hp
  refine ⟨(L).equivalence a, ?_⟩
  have h : diskLift flow.b.toSL2R (flow.deck ((L).equivalence a) w) =
      diskLift flow.b.toSL2R z := by
    apply flow.F.symm.injective
    rw [flow.reference_deck, lift_action]
    exact ha
  rw [← diskRead_lift flow.b.toSL2R hz, ← h, diskRead_lift _ (flow.deck_mem _ _)]

theorem MarkedFlow.sheets : Lift.Sheets (𝔻₀) flow.deck flow.affineDisk := by
  refine ⟨isOpen_ball, fun _ hz => flow.deck_one hz, flow.deck_mul, flow.deck_mem,
    fun a _ hz => flow.deck_smooth a hz, (fun z _ => flow.deck_free z), ?_,
    fun _ hz => flow.affine_regular hz⟩
  intro z hz w _
  refine ⟨flow.deck_of_value hz, ?_⟩
  rintro ⟨a, rfl⟩
  exact flow.deck_proj a w

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
