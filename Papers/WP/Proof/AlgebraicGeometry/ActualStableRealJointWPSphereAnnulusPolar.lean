import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusNegative

/-! Positive angular direction of the actual circle parameter in the marked plane. -/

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

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

def polarPoint (z : A₀) : ℂ := z.1 * (circleParam z.2 : ℂ)

def polarRay : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

def polarPhase : (ℝ × ℝ) →L[ℝ] ℂ :=
  ((2 * π : ℂ) * Complex.I) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem polar_formula :
    polarPoint = polarRay * (Complex.exp ∘ polarPhase) := by
  funext z
  change z.1 * (circleParam z.2 : ℂ) =
    (z.1 : ℂ) * Complex.exp ((2 * π : ℂ) * Complex.I * z.2)
  rw [circleParam, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  ring_nf

theorem polar_radius {z : ℝ × ℝ} (hz : 0 < z.1) : ‖polarPoint z‖ = z.1 := by
  rw [polarPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  simp only [mem_sphere_zero_iff_norm.mp (circleParam z.2).property, mul_one]

theorem polar_smooth : ContDiff ℝ 1 polarPoint := by
  rw [polar_formula]
  change ContDiff ℝ 1 (fun z => polarRay z * Complex.exp (polarPhase z))
  fun_prop

theorem polar_derivative (z : ℝ × ℝ) :
    fderiv ℝ polarPoint z (0, 1) =
      (2 * π * z.1) • (Complex.I • fderiv ℝ polarPoint z (1, 0)) := by
  have h := ((Complex.hasDerivAt_exp (polarPhase z)).hasFDerivAt.restrictScalars ℝ).comp z
    polarPhase.hasFDerivAt
  rw [polar_formula, (polarRay.hasFDerivAt.mul h).fderiv]
  simp [polarRay, polarPhase, Complex.real_smul]
  ring

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
