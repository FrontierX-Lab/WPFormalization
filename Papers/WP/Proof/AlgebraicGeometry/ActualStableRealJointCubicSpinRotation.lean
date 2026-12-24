import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugeOrbitStep

/-! Read the real rotation through the forgetting map and the actual compact angular connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))

local notation "W" => RealModel (WP.dimension g (n + 1))
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
open WP.Geometry.Cohomology OpenSmoothChartArrows WP.External.TopPairing

def realRotation (t : Fin n) (Y : V → V) (b : W) : W :=
  (R₀).symm (spinVector hr i t Y ((R₀) b))

theorem rotation_deriv (t : Fin n) {Y : V → V} {b : W} (hb : (R₀) b ∈ U₀)
    (hf : fderiv ℂ (m₀) ((R₀) b) (Y ((R₀) b)) = 0)
    (hr' : fderiv ℂ ((F).density i t) ((R₀) b) (Y ((R₀) b)) = 1) :
    fderiv ℝ ((F).chartMap i) b (realRotation hr i t Y b) = 0 ∧
      fderiv ℝ ((sectionAt hr t).coord i) b (realRotation hr i t Y b) =
        spinRate ((sectionAt hr t).coord i b) := by
  obtain ⟨hvp,hvd⟩ := spin_vertical hr i t hf hr'
  have ha := (((F).analytic i _ hb).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp b
    (R₀).hasFDerivAt
  have hd := (complexify (WP.dimension g n)).symm.hasFDerivAt.comp b ha
  have he := (((F).analytic_density i t _ hb).differentiableAt.hasFDerivAt.restrictScalars
    ℝ).comp b (R₀).hasFDerivAt
  constructor
  · rw [Projection.chartMap,hd.fderiv]
    change (complexify (WP.dimension g n)).symm
      (fderiv ℂ (m₀) ((R₀) b) ((R₀) (realRotation hr i t Y b))) = 0
    rw [realRotation, ContinuousLinearEquiv.apply_symm_apply, hvp, map_zero]
  change fderiv ℝ ((F).density i t ∘ ⇑(R₀)) b _ = _
  rw [he.fderiv]
  change fderiv ℂ ((F).density i t) ((R₀) b) ((R₀) (realRotation hr i t Y b)) = _
  rw [realRotation,ContinuousLinearEquiv.apply_symm_apply,hvd]
  rfl

theorem rotation_angle (t : Fin n) {b : W} (hb : b ∈ (Y₀).chart i)
    (hz : ((sectionAt hr t).coord i) b ≠ 0) (v : W)
    (hv : fderiv ℝ ((sectionAt hr t).coord i) b v =
        spinRate ((sectionAt hr t).coord i b)) (ε : ℝ) :
    collisionAngular hr t ε i b ![v] - 1 =
      -realChernCoefficient ((localized hr t ε).localForm i b ![v]) := by
  rw [collisionAngular,Collision.Weight.angle_apply _ _ hb hz, hv, spinRate,
    inv_mul_cancel_left₀ hz]
  simp only [Complex.mul_I_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero, Complex.re_ofNat]
  rw [div_self (by positivity)]
  ring

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
