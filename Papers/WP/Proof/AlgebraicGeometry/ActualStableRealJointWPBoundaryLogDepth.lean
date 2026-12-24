import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryGradient
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHarmonic

/-! Exact radial derivative and trace identities at a nonzero holomorphic parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {f : Model d → ℂ}
def logDepth (f : Model d → ℂ) (y : E) := 1 - Real.log (‖f (c y)‖ ^ 2)

theorem logDepth_eq (f : Model d → ℂ) (y : E) :
    logDepth f y = depth (Complex.normSq (f (c y))) := by
  rw [logDepth, depth, Complex.normSq_eq_norm_sq]

theorem logDepth_smooth (hf : AnalyticAt ℂ f (c x)) (hn : f (c x) ≠ 0) :
    ContDiffAt ℝ ∞ (logDepth f) x :=
  contDiffAt_const.sub ((((hf.contDiffAt.restrict_scalars ℝ).comp x
    (complexify d).contDiff.contDiffAt).norm_sq ℝ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))

theorem logDepth_trace (hf : AnalyticAt ℂ f (c x)) (hn : f (c x) ≠ 0) (u : E) :
    dir u (dir u (logDepth f)) x + dir (J u) (dir (J u) (logDepth f)) x = 0 := by
  let r (y : E) := Real.log (‖f (c y)‖ ^ 2)
  have h (v : E) : dir v (logDepth f) = -dir v r := by
    funext y
    change fderiv ℝ (fun y => 1 - r y) y v = -fderiv ℝ r y v
    rw [fderiv_const_sub, _root_.neg_apply]
  have hh := Boundary.log_harmonic hf hn u
  rw [h u, h (J u)]
  simp only [dir, fderiv_neg, _root_.neg_apply, ← neg_add]
  exact neg_eq_zero.mpr hh

theorem logDepth_square (hf : AnalyticAt ℂ f (c x)) (hn : f (c x) ≠ 0) (u : E) :
    (dir u (logDepth f) x) ^ 2 + (dir (J u) (logDepth f) x) ^ 2 =
      4 * ‖fderiv ℝ (f ∘ c) x u‖ ^ 2 / ‖f (c x)‖ ^ 2 := by
  let z := f (c x)
  let h := (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify d).hasFDerivAt
  have hv : fderiv ℝ (f ∘ c) x (J u) = Complex.I * fderiv ℝ (f ∘ c) x u := by
    rw [h.fderiv]
    change fderiv ℂ f (c x) (c (J u)) = Complex.I * fderiv ℂ f (c x) (c u)
    rw [complex_rotation, map_smul, smul_eq_mul]
  have he (v : E) : dir v (logDepth f) x =
      -(‖z‖ ^ 2)⁻¹ * (2 * (fderiv ℝ (f ∘ c) x v * star z).re) := by
    have hl := ((h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).const_sub 1)
    rw [dir, h.fderiv]
    change fderiv ℝ (fun y => 1 - Real.log (‖(f ∘ c) y‖ ^ 2)) x v = _
    rw [hl.fderiv]
    simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, two_smul,
      _root_.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner,
      Function.comp_apply, ← two_mul, neg_mul, Complex.star_def, z]
  rw [he, he, hv, mul_assoc Complex.I, Complex.I_mul_re]
  have hx : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  let w := fderiv ℝ (f ∘ c) x u
  have hp : (w * star z).re ^ 2 + (w * star z).im ^ 2 = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow, ← norm_star z, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
    ring
  change _ = 4 * ‖w‖ ^ 2 / ‖z‖ ^ 2
  field_simp
  nlinarith only [hp]

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
