import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCoordinatesFN

/-! The two-form of the original cuff pairing on a chart. -/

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

open ContinuousAlternatingMap Physical.Liouville
local notation "d₄" => WP.dimension 0 4
local notation "I₄" => Fin (pantsDimension 0 4)

def lengthTwist (l t : V →L[ℝ] ℝ) : Alt d₄ 2 :=
  alternatizeUncurryFin (l.smulRight (ofSubsingleton ℝ V ℝ (0 : Fin 1) t))

theorem lengthTwist_apply (l t : V →L[ℝ] ℝ) (v w : V) :
    lengthTwist l t ![v, w] = l v * t w - l w * t v := by
  simp [lengthTwist, alternatizeUncurryFin_apply, Fin.sum_univ_two,
    sub_eq_add_neg, show Fin.removeNth (1 : Fin 2) ![v, w] 0 = v from rfl]

def readCuffs (q : V → X₄) (x : V) : Alt d₄ 2 :=
  ∑ j : I₄, lengthTwist (fderiv ℝ (cuff (actualWPPants 0 4 h₄) j ∘ q) x)
    (fderiv ℝ (fun z => raw (intrinsicFN (F₄)) (q z) j) x)

theorem read_cuffs (q : V → X₄) (x v w : V) :
    readCuffs q x ![v, w] = cuffPairing (intrinsicFN (F₄)) q x v w := by
  simp only [readCuffs, ContinuousAlternatingMap.sum_apply, lengthTwist_apply]
  rfl

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
