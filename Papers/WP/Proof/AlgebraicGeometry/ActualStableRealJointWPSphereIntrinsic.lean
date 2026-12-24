import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCuffForm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleUnique

/-! The actual two-form on the four-pointed sphere is independent of local markings. -/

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

local notation "d₄" => WP.dimension 0 4
open SmoothCurves

def intrinsic (z : V) : Alt d₄ 2 := by
  classical
  exact if hz : z ∈ smoothOpen h₄ i then readCuffs (localSection i z hz) z else 0

theorem intrinsic_apply (z : V) (hz : z ∈ smoothOpen h₄ i) {q : V → X₄}
    (hq : ∀ᶠ y in 𝓝 z, Represented q y ∧
      ∃ h, (genusZero_moduli h₄).proj (Y₀ y) h = forgetMarking P₄ 0 (q y)) (v w : V) :
    intrinsic i z ![v, w] = cuffPairing (intrinsicFN (F₄)) q z v w := by
  classical
  rw [intrinsic, dite_eq_left hz, read_cuffs]
  refine single_cuff_unique (F₄) (by decide) ?_ v w
  filter_upwards [local_section i z hz, hq] with y hy hy'
  obtain ⟨_, he⟩ := hy.2
  obtain ⟨_, he'⟩ := hy'.2
  exact ⟨hy.1, hy'.1, he.symm.trans he'⟩

theorem intrinsic_near (x : V) (hx : x ∈ smoothOpen h₄ i) :
    ∀ᶠ z in 𝓝 x, ∀ v w : V, intrinsic i z ![v, w] =
      cuffPairing (intrinsicFN (F₄)) (localSection i x hx) z v w := by
  filter_upwards [(smooth_open h₄ i).eventually_mem hx,
    (local_section i x hx).eventually_nhds] with z hz hq using intrinsic_apply i z hz hq

theorem intrinsic_continuous (x : V) (hx : x ∈ smoothOpen h₄ i) (v w : V) :
    ContinuousAt (fun z => intrinsic i z ![v, w]) x := by
  have h := (local_section i x hx).self_of_nhds.1
  exact (cuff_continuous (F₄) h v w).congr
    ((intrinsic_near i x hx).mono fun _ he => (he v w).symm)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
