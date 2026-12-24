import Papers.WP.Proof.Analysis.GaussianSaddleEven
import Papers.WP.Proof.Analysis.GaussianSaddleIntegral

/-! A fixed analytic circle controls both rescaled saddle values uniformly. -/

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
namespace WP.Analysis

def saddleProfile (A R : ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  A z * Complex.exp ((t : ℂ) ^ 2 * R z)

theorem saddle_circle {A R : ℂ → ℂ} {γ v : ℝ}
    (hA : AnalyticAt ℂ A 0) (hR : AnalyticAt ℂ R 0)
    (hR0 : R 0 = -(v : ℂ) / 2) (hγ : γ < v / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ t u : ℝ, |u| ≤ r / 2 →
      ‖saddleProfile A R t u + saddleProfile A R t (-u) -
        (saddleProfile A R t 0 + saddleProfile A R t 0)‖ ≤
        4 * ((‖A 0‖ + 1) * Real.exp (-γ * t ^ 2)) * (|u| / r) ^ 2 := by
  have h0 : (R 0).re < -γ := by
    rw [hR0]
    simp only [Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re]
    linarith
  have h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), (R z).re < -γ :=
    (Complex.continuous_re.continuousAt.comp hR.continuousAt).eventually (gt_mem_nhds h0)
  have h₂ := hA.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖A 0‖ < ‖A 0‖ + 1 by linarith))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((hA.eventually_analyticAt.and hR.eventually_analyticAt).and h₁).and h₂)
  refine ⟨r,hr,fun t u hu => ?_⟩
  have hd : DifferentiableOn ℂ (saddleProfile A R t) (Metric.closedBall 0 r) := by
    intro z hz
    obtain ⟨⟨⟨h,k⟩,_⟩,_⟩ := hb hz
    exact (h.differentiableAt.mul
      ((k.differentiableAt.const_mul ((t : ℂ) ^ 2)).cexp)).differentiableWithinAt
  have hs (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) :
      ‖saddleProfile A R t z‖ ≤ (‖A 0‖ + 1) * Real.exp (-γ * t ^ 2) := by
    obtain ⟨⟨_,hx⟩,hy⟩ := hb (Metric.sphere_subset_closedBall hz)
    rw [saddleProfile,norm_mul,Complex.norm_exp,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    refine mul_le_mul hy.le (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hx.le (sq_nonneg _)
  simpa only [Complex.ofReal_neg,Complex.norm_real,Real.norm_eq_abs] using
    saddle_even_remainder _ hr (by positivity) hd hs (u : ℂ)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu)

end WP.Analysis
