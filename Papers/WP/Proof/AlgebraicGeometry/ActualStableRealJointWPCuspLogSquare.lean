import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspInverseScale

/-! The harmonic radial parameter and its first derivative on the punctured plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

def logSquare (z : ℂ) := Real.log (‖z‖ ^ 2)

theorem log_square (z : ℂ) : logSquare z = 2 * Real.log ‖z‖ := by
  rw [logSquare, Real.log_pow]
  norm_num

theorem log_square_smooth (hz : z ≠ 0) : ContDiffAt ℝ ∞ logSquare z :=
  (contDiffAt_id.norm_sq ℝ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem log_square_zero (hz : z ≠ 0) :
    dir 1 (dir 1 logSquare) z + dir Complex.I (dir Complex.I logSquare) z = 0 := by
  have hh : HarmonicAt logSquare z :=
    Relative.log_unit (g := id) analyticAt_id hz (Eventually.of_forall fun w => by
      rw [id_eq, Complex.normSq_eq_norm_sq, logSquare])
  rw [← planar (log_square_smooth hz)]
  exact hh.2.eq_of_nhds

theorem log_square_bound (hz : z ≠ 0) {b : ℂ} (hb : ‖b‖ = 1) :
    ‖dir b logSquare z‖ ≤ 2 / ‖z‖ := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  change ‖fderiv ℝ (fun x : ℂ => Real.log (‖id x‖ ^ 2)) z b‖ ≤ _
  rw [h.fderiv]
  simp only [id_eq, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, two_smul, _root_.add_apply, ←
      two_mul]
  rw [norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) z b) (by norm_num))
      (by positivity)).trans ?_
  rw [hb]
  have h' := norm_ne_zero_iff.mpr hz
  exact le_of_eq (by field_simp)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
