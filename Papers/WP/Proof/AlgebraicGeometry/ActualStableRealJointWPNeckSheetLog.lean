import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCollision

/-! An explicit logarithm of the double cover on the right half-disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

def branchUnit (z : ℂ) := 2 * dslope (fun w => Complex.sinh (w/2)) 0 z ^ 2

theorem branch_product (z : ℂ) : branchUnit z * z ^ 2 = Complex.cosh z - 1 := by
  let f := fun w : ℂ => Complex.sinh (w/2)
  have h : z * dslope f 0 z = f z := by
    simpa using sub_smul_dslope_of_zero (f := f) (a := 0) (by simp [f]) z
  calc
    _ = 2 * (z * dslope f 0 z) ^ 2 := by unfold branchUnit f; ring
    _ = _ := by
      rw [h,show Complex.cosh z = Complex.cosh (2 * (z/2)) from by congr 1; ring,
        Complex.cosh_two_mul,Complex.cosh_sq]
      unfold f
      ring

theorem branch_unit_eventually :
    ∀ᶠ z in 𝓝 (0 : ℂ), branchUnit z ∈ Complex.slitPlane := by
  let f := fun w : ℂ => Complex.sinh (w/2)
  have h : HasDerivAt f (1/2) 0 := by
    simpa [f] using! (Complex.hasDerivAt_sinh ((0 : ℂ) / 2)).comp 0
      ((hasDerivAt_id' (0 : ℂ)).div_const (2 : ℂ))
  have hc : ContinuousAt branchUnit 0 :=
    continuousAt_const.mul ((continuousAt_dslope_same.mpr h.differentiableAt).pow 2)
  apply hc.eventually
  apply Complex.isOpen_slitPlane.mem_nhds
  change 2 * dslope f 0 0 ^ 2 ∈ Complex.slitPlane
  rw [dslope_same,h.deriv]
  left
  norm_num [Complex.mul_re,Complex.mul_im,pow_two]

def branchLog (z : ℂ) := Complex.log (branchUnit z) + 2 * Complex.log z

theorem turn_log {t : ℝ} (ht : 0 < t) :
    branchLog (t * Complex.I) = branchLog (-(t * Complex.I)) + tw := by
  have ht' : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hu : branchUnit (-(t * Complex.I)) = branchUnit (t * Complex.I) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ht')
    rw [branch_product,← neg_sq ((t : ℂ) * Complex.I),branch_product,Complex.cosh_neg]
  rw [branchLog,branchLog,hu,← mul_neg,Complex.log_ofReal_mul ht Complex.I_ne_zero,
    Complex.log_ofReal_mul ht (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_I,Complex.log_neg_I]
  ring


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
