import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusPolar

/-! Angular and radial derivatives on a holomorphic family in the original real chart. -/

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
local notation "c₀" => complexify 1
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

local notation "Y" => Model (WP.dimension 0 4)

def polarAxes : V →L[ℝ] (ℝ × ℝ) :=
  (Complex.reCLM.prod Complex.imCLM).comp
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp (c₀).toContinuousLinearMap)

theorem polar_axes : polarAxes e₄ = (1, 0) ∧ polarAxes r₄ = (0, 1) := by
  have h (v : V) : polarAxes v = (((c₀) v 0).re, ((c₀) v 0).im) := rfl
  simp [h, complex_rotation, horizontal]

def chartMotion (y : ℂ → Y) : (ℝ × ℝ) → V := (c₀).symm ∘ y ∘ polarPoint

theorem chart_smooth {y : ℂ → Y} {z : ℝ × ℝ}
    (hy : AnalyticAt ℂ y (polarPoint z)) : ContDiffAt ℝ 1 (chartMotion y) z :=
  (c₀).symm.contDiff.contDiffAt.comp z ((hy.contDiffAt.restrict_scalars ℝ).comp z
    polar_smooth.contDiffAt)

theorem chart_motion {y : ℂ → Y} {z : ℝ × ℝ}
    (hy : AnalyticAt ℂ y (polarPoint z)) :
    fderiv ℝ (chartMotion y) z (0, 1) =
      (2 * π * z.1) • J₄ (fderiv ℝ (chartMotion y) z (1, 0)) := by
  have hp := (polar_smooth.differentiable one_ne_zero z).hasFDerivAt
  have hh := hy.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have ht := (c₀).symm.hasFDerivAt.comp z (hh.comp z hp)
  unfold chartMotion
  rw [ht.fderiv]
  apply (c₀).injective
  let A := (fderiv ℂ y (polarPoint z)).restrictScalars ℝ
  let v := fderiv ℝ polarPoint z
  change (c₀) ((c₀).symm (A (v (0, 1)))) =
    (c₀) ((2 * π * z.1) • J₄ ((c₀).symm (A (v (1, 0)))))
  have hv : v (0, 1) = (2 * π * z.1) • (Complex.I • v (1, 0)) := polar_derivative z
  rw [map_smul, complex_rotation, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hv, map_smul]
  exact congrArg ((2 * π * z.1) • ·) (map_smul (fderiv ℂ y (polarPoint z)) Complex.I (v (1, 0)))

def polarCenter (z : ℝ × ℝ) (v : V) : ℝ × ℝ := z + polarAxes v

theorem polar_center (z : ℝ × ℝ) : polarCenter z 0 = z := by simp [polarCenter]

theorem polar_linear (z : ℝ × ℝ) : HasFDerivAt (polarCenter z) polarAxes 0 :=
  polarAxes.hasFDerivAt.const_add z

theorem polar_regular (z : ℝ × ℝ) : ContDiff ℝ 1 (polarCenter z) := by
  unfold polarCenter
  fun_prop

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
