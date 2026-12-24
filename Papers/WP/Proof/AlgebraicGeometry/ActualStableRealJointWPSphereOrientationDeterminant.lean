import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationPlane

/-! The cuff area transforms by the complex squared derivative under a holomorphic parameter. -/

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
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

open Monodromy

local notation "GQ" => genusZero_moduli h₄
local notation "FQ" => coords (Fᵢ)
local notation "Ω" => ({(0 : ℂ), 1} : Set ℂ)ᶜ
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4
local notation "M₀" => BorderedWP.Moduli (P₄) 0

theorem line_det (A : ℂ →L[ℝ] ℂ) (v : ℂ) :
    (A v).re * (A (Complex.I * v)).im - (A (Complex.I * v)).re * (A v).im =
      A.det * ‖v‖ ^ 2 := by
  have hh (z : ℂ) : A z = z.re * A 1 + z.im * A Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, ← Complex.real_smul, map_smul, Complex.real_smul]
    have he : A (z.re : ℂ) = z.re * A 1 := by
      rw [← Complex.real_smul, ← map_smul, Complex.real_smul, mul_one]
    rw [he]
  rw [hh v, hh (Complex.I * v), ← Complex.normSq_eq_norm_sq, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
  ring

theorem fnPlane_pull {q : ℂ → X₄} {x : V} {f : Y → ℂ}
    (hf : AnalyticAt ℂ f (c₀ x)) (hq : ContDiffAt ℝ 1 (FQ ∘ q) (f (c₀ x))) :
    cuffPairing (Fᵢ) (q ∘ f ∘ (c₀)) x e₄ r₄ =
      (fderiv ℝ (fnPlane ∘ q) (f (c₀ x))).det * ‖fderiv ℂ f (c₀ x) ((c₀) e₄)‖ ^ 2 := by
  have hd := (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (c₀).hasFDerivAt
  have ht := (fnPlane_smooth hq).hasFDerivAt.comp x hd
  rw [fnPlane_jacobian (q := q ∘ f ∘ (c₀)) ht.differentiableAt]
  let A := fderiv ℝ (fnPlane ∘ q) (f (c₀ x))
  let T := fderiv ℂ f (c₀ x)
  have he (u : V) : fderiv ℝ (fnPlane ∘ q ∘ f ∘ (c₀)) x u = A (T (c₀ u)) := by
    change fderiv ℝ ((fnPlane ∘ q) ∘ f ∘ (c₀)) x u = _
    rw [ht.fderiv]
    rfl
  have hr : (c₀) r₄ = Complex.I • (c₀) e₄ := complex_rotation e₄
  simp only [he, hr, map_smul, smul_eq_mul]
  exact line_det A (T (c₀ e₄))

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
