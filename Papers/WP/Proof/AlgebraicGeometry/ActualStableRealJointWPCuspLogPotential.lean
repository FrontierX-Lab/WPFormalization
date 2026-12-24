import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMassSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFill

/-! A cusp potential splits into a smooth term and one iterated logarithm. -/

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


variable {q : ℂ → ℂ}


def logPotential (q : ℂ → ℂ) (z : ℂ) := Real.log (logSquare (q z))

theorem split_potential (hq : CuspCoordinate q 0) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      -cuspLog q z - 2 * Real.log ‖z‖ = g z + 2 * logPotential q z := by
  let g := fun z => logSquare (dslope q 0 z) - logSquare (deriv q z) - Real.log 2
  have hd := slope_holomorphic hq.1
  have hn : dslope q 0 0 ≠ 0 := by rw [dslope_same]; exact hq.2.2
  have hs : ContDiffAt ℝ ∞ g 0 :=
    (((log_square_smooth hn).comp 0 (hd.contDiffAt.restrict_scalars ℝ)).sub
      ((log_square_smooth hq.2.2).comp 0
        (hq.1.deriv.contDiffAt.restrict_scalars ℝ))).sub contDiffAt_const
  refine ⟨g, hs, ?_⟩
  have ht := hq.1.continuousAt.tendsto.norm
  rw [hq.2.1, norm_zero] at ht
  filter_upwards [eventually_nhdsWithin_iff.mp hq.ne_zero,
    ht.eventually (gt_mem_nhds zero_lt_one)] with z hz hq' hn'
  have he := norm_ne_zero_iff.mpr (hz hn')
  have hn'' := norm_ne_zero_iff.mpr hn'
  have hl := (Real.log_neg (norm_pos_iff.mpr (hz hn')) hq').ne
  simp only [g, logPotential, cuspLog, log_square, dslope_of_ne q hn',
    slope_def_field, hq.2.1, sub_zero, norm_div, Real.log_div he hn'',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hl]
  ring

theorem potential_diff (ha : AnalyticAt ℂ q z) (hn : q z ≠ 0) (hl : ‖q z‖ < 1) :
    ContDiffAt ℝ ∞ (logPotential q) z := by
  have ht := Real.log_neg (norm_pos_iff.mpr hn) hl
  exact ((log_square_smooth hn).comp z
    (ha.contDiffAt.restrict_scalars ℝ)).log (by
      rw [Function.comp_apply, log_square]; exact mul_ne_zero (by norm_num) ht.ne)


theorem potential_bound (ha : AnalyticAt ℂ q z) (hn : q z ≠ 0) (hl : ‖q z‖ < 1)
    (b : ℂ) :
    ‖dir b (logPotential q) z‖ ≤ ‖b‖ * ‖deriv q z‖ / (‖q z‖ * |Real.log ‖q z‖|) := by
  have ht := (Real.log_neg (norm_pos_iff.mpr hn) hl).ne
  have he := norm_ne_zero_iff.mpr hn
  have hm : Real.log (‖q z‖ ^ 2) ≠ 0 := by
    rw [Real.log_pow]; exact mul_ne_zero (by norm_num) ht
  have h := (((ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq.log
    (pow_ne_zero 2 he)).log hm)
  unfold dir logPotential logSquare
  rw [h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    two_smul, _root_.add_apply, ← two_mul]
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) (q z) (b * deriv q z))
      (by norm_num)) (by positivity)) (by positivity)).trans ?_
  rw [norm_mul, Real.norm_eq_abs, Real.log_pow, abs_mul]
  norm_num
  exact le_of_eq (by field_simp)


theorem potential_square (ha : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hn : q z ≠ 0) (hl : ‖q z‖ < 1) (b : ℂ) :
    (dir b (logPotential q) z)^2 ≤ 2 * ‖b‖^2 * Real.exp (cuspLog q z) := by
  have ht := (Real.log_neg (norm_pos_iff.mpr hn) hl).ne
  have he := norm_ne_zero_iff.mpr hn
  have h := pow_le_pow_left₀ (norm_nonneg _) (potential_bound ha hn hl b) 2
  rw [Real.norm_eq_abs, sq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [cuspLog, Real.exp_sub, Real.exp_sub, Real.exp_sub, two_mul (Real.log _),
    two_mul (Real.log _), two_mul (Real.log _),
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hd),
    Real.exp_log (norm_pos_iff.mpr hn), Real.exp_log (by norm_num : (0:ℝ)<2),
    Real.exp_log_eq_abs ht]
  field_simp

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
