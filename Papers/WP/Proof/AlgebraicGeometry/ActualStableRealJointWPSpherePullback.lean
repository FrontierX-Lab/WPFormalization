import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereIntrinsic

/-! Unconditional marked WP pullback on the actual four-pointed sphere. -/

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

open SmoothCurves

theorem intrinsic_pullback :
    CuffPullback (hr := h₄) (sectionFN (F₄) (zero_is_section (intrinsicFN (F₄))))
      (genusZero_moduli h₄) intrinsic := by
  apply single_pullback (F₄) (C₄) (by decide)
  intro j x hx
  refine ⟨localSection j x hx, ?_⟩
  filter_upwards [local_section j x hx, intrinsic_near j x hx] with z hz hw
  exact ⟨hz.1, hz.2, hw⟩

theorem class_of_intrinsic (c : DegreeTwo h₄) (h : RepresentsCurrent h₄ c intrinsic) :
    CuffClass h₄ c :=
  ⟨_, zero_is_section (intrinsicFN (F₄)), genusZero_moduli h₄, intrinsic, intrinsic_pullback, h⟩

theorem class_of_current
    (h : RepresentsCurrent h₄ ((2 * Real.pi ^ 2) • logarithmic h₄) intrinsic) :
    HasCuffClass h₄ (cohomologyData 0 4) := by
  rw [cohomologyData_stable h₄]
  exact stableData_cuff_class h₄ (class_of_intrinsic _ h)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
