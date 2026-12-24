import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCoordinatesFN

/-! Local sections of the actual marked quotient represented on the original smooth atlas. -/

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
variable (i : Index (families h₄))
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

theorem marked_section (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∃ q : V → X₄, ∀ᶠ y in 𝓝 x, Represented q y ∧
      ∃ h, (genusZero_moduli h₄).proj (Y₀ y) h = forgetMarking P₄ 0 (q y) := by
  obtain ⟨r, hu⟩ := marked_coordinates i x hx
  refine ⟨toMarkedClass ∘ r, ?_⟩
  filter_upwards [hu] with y hy
  obtain ⟨hs, he⟩ := hy.1
  exact ⟨(single_represented_iff (F₄) (by decide)).mpr hy.2, hs,
    UniformizedBy.unique h₄ _ (r y) (genusZero_uniformizes h₄ (Y₀ y)).choose_spec he⟩

def localSection (x : V) (hx : x ∈ smoothOpen h₄ i) : V → X₄ :=
  (marked_section i x hx).choose

theorem local_section (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∀ᶠ y in 𝓝 x, Represented (localSection i x hx) y ∧
      ∃ h, (genusZero_moduli h₄).proj (Y₀ y) h = forgetMarking P₄ 0 (localSection i x hx y) := by
  exact (marked_section i x hx).choose_spec

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
