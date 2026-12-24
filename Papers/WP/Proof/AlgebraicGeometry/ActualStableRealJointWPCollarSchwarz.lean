import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPoincare

/-! Cauchy after half-plane normalization bounds the pulled area on the logarithmic cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open scoped ComplexConjugate
open Physical.Liouville

theorem developing_derivative {g : ℂ → ℂ} {z : ℂ} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableOn ℂ g (Metric.ball z t))
    (hi : ∀ w ∈ Metric.ball z t, 0 < (g w).im) :
    ‖deriv g z‖ ≤ 4 * (g z).im / t := by
  let a := g z
  have hz : z ∈ Metric.ball z t := Metric.mem_ball_self ht
  have ha : 0 < a.im := hi z hz
  have hn (w : ℂ) (hw : w ∈ Metric.ball z t) : g w - conj a ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.conj_im] at he
    linarith only [he, hi w hw, ha]
  let f := (fun w => g w - a) / (fun w => g w - conj a)
  have hf : DifferentiableOn ℂ f (Metric.ball z t) :=
    (hd.sub_const _).div (hd.sub_const _) hn
  have hs : Metric.closedBall z (t / 2) ⊆ Metric.ball z t :=
    Metric.closedBall_subset_ball (by linarith)
  have hb : ∀ w ∈ Metric.sphere z (t / 2), ‖f w‖ ≤ 1 := by
    intro w hw
    have hw' := hs (Metric.sphere_subset_closedBall hw)
    simp only [f, Pi.div_apply, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (hn w hw')), one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith only [mul_pos (hi w hw') ha]
  have hb' := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos ht)
    (hf.diffContOnCl_ball hs) hb
  have hg := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf' : deriv f z = deriv g z / (a - conj a) := by
    rw [show deriv f z = _ from ((hg.sub_const a).div (hg.sub_const (conj a)) (hn z hz)).deriv]
    change (deriv g z * (a - conj a) - (a - a) * deriv g z) / (a - conj a) ^ 2 = _
    have he : a - conj a ≠ 0 := hn z hz
    rw [sub_self, zero_mul, sub_zero]
    field_simp
  have hq : ‖a - conj a‖ = 2 * a.im := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hf', norm_div, hq, div_le_iff₀ (by positivity)] at hb'
  refine hb'.trans_eq ?_
  change _ = 4 * a.im / t
  ring

theorem developing_area {g : ℂ → ℂ} {z : ℂ} {t φ : ℝ} (ht : 0 < t)
    (hd : DifferentiableOn ℂ g (Metric.ball z t))
    (hi : ∀ w ∈ Metric.ball z t, 0 < (g w).im) (hp : PullMetric φ g z) :
    Real.exp φ ≤ 8 / t ^ 2 := by
  obtain ⟨h, _, he⟩ := hp
  have hv := pow_le_pow_left₀ (norm_nonneg _) (developing_derivative ht hd hi) 2
  rw [← Complex.normSq_eq_norm_sq, ← he, div_pow, mul_pow] at hv
  apply le_of_mul_le_mul_right _ (show 0 < (g z).im ^ 2 by positivity)
  convert mul_le_mul_of_nonneg_left hv (show 0 ≤ (1 : ℝ) / 2 by norm_num) using 1 <;> ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
