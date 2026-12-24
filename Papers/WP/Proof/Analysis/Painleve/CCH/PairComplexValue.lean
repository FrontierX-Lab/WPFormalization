import Papers.WP.Proof.Analysis.Painleve.CCH.PairRealEquation
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The actual principal-branch analytic reconstruction and its geometry. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Filter
open scoped Topology
open WP.External.PainleveAnalytic

/-- The positive real normalization of the principal square root. -/
def pairComplexValue (ρ : ℝ) (A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.sqrt z / (Real.sqrt ρ : ℂ) * A z + B z

lemma pairComplexValue_ofReal {ρ x : ℝ} (hx : 0 ≤ x) (A B : ℂ → ℂ) :
    pairComplexValue ρ A B x = pairRealValue ρ A B x := by
  unfold pairComplexValue pairRealValue
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hx)]
  simp only [Complex.ofReal_re, Real.sqrt_div hx, Complex.ofReal_div]

lemma pairComplexValue_analytic {ρ : ℝ} {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ))
    (hB : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairComplexValue ρ A B) (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane
  exact ((hs.mono inter_subset_left).div_const.mul (hA.mono inter_subset_right)).add (hB.mono inter_subset_right)

lemma pair_local_domain_preconnected {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  have hr : 0 < ρ / 2 := half_pos hρ
  have hm : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using (half_lt_self hρ)
  have hs := (Complex.starConvex_ofReal_slitPlane hr).inter ((convex_ball (0 : ℂ) ρ).starConvex hm)
  exact (hs.isPathConnected ⟨Complex.ofReal_mem_slitPlane.mpr hr, hm⟩).isConnected.isPreconnected

lemma pair_local_domain_mem_borelSlit {ρ : ℝ} (hρ1 : ρ ≤ 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ) : 1 - z ∈ borelSlit := by
  rcases hz.1 with hre | him
  · right
    simp only [Complex.sub_re, Complex.one_re]
    rw [abs_lt]
    have hzre := (Complex.re_le_norm z).trans_lt (show ‖z‖ < ρ by simpa only [mem_ball, dist_zero_right] using hz.2)
    constructor <;> linarith
  · left
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] using him

lemma pair_borelSlit_mem_local_domain {ρ : ℝ} (_hρ1 : ρ ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) (hs : 1 - z ∈ borelSlit) :
    z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ := by
  refine ⟨?_, hz⟩
  rcases hs with him | hre
  · right
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] using him
  · left
    have h := (abs_lt.mp hre).2
    simpa only [Complex.sub_re, Complex.one_re, sub_lt_self_iff] using h

lemma nativeBorelLocalQ_analytic_on_pair_domain {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    AnalyticOnNhd ℂ nativeBorelLocalQ (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  intro z hz
  exact (nativeBorelPrimitiveQ_analytic _ (pair_local_domain_mem_borelSlit hρ1 hz)).comp
    (analyticAt_const.sub analyticAt_id)

lemma complexSqrt_hasDerivAt_inverse {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt ((Complex.sqrt z)⁻¹ / 2) z := by
  convert Complex.hasDerivAt_sqrt hz using 1
  rw [Complex.sqrt, show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, Complex.cpow_neg]

lemma pairComplexValue_hasDerivAt {ρ : ℝ} {A B : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) :
    HasDerivAt (pairComplexValue ρ A B)
      (((Complex.sqrt z)⁻¹ / 2 / (Real.sqrt ρ : ℂ)) * A z +
        (Complex.sqrt z / (Real.sqrt ρ : ℂ)) * deriv A z + deriv B z) z :=
  (((complexSqrt_hasDerivAt_inverse hz).div_const (Real.sqrt ρ : ℂ)).mul hA.hasDerivAt).add hB.hasDerivAt

end WP.Analysis.PainleveBorel
