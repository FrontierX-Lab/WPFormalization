import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCuspLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueEndSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralCharacter

/-! The actual Levi defect is the fibre trace plus the four prescribed residues. -/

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



open Forget Forget.Descent Pieces.Moving Collision.FibrePatch Forget.Fibre.System
open Drop Physical.Liouville Physical.Boundary
local notation "U₀" => velocity (MarkedFlow.regular flow) e₄
local notation "V₀" => velocity (MarkedFlow.regular flow) r₄
local notation "ρ₀" => MarkedFlow.f flow x

variable (μ : SourceMetric h₄) {W : NormalWindows (frames h₄)} (hW : AdaptedWindows W)
local notation "v₄" => interiorValue μ fourMetric hW

theorem MarkedFlow.levi_generator_sum (hx : x ∈ smoothOpen h₄ i) :
    ∃ (S : Forget.Fibre.System (forget h₄) (Y₀ x)) (z : W₄ → ℝ),
      cup ρ₀ U₀ V₀ = diff z ∧
      leviCoefficient (v₄ i) x + intrinsic i x ![e₄, r₄] =
        nativeTrace hx.1 S (c₀ e₄) (c₀ r₄) +
          ∑ t, residue ρ₀ U₀ V₀ z (ConjClasses.mk ((P₄).generator t)) := by
  obtain ⟨S,a,b,c,d,z,hm,hp,hz,he⟩ := flow.levi_residues μ hW hx
  have hc := MarkedFlow.peripheral_character i flow S (flow.system_lift S)
  exact ⟨S,z,hz,he.trans (congrArg (_ + ·) (end_sum hc hm hp (residue ρ₀ U₀ V₀ z)))⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
