import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Logarithm
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.DoubleSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.WaistLog
open Complex Set
open WP.V5.Spectral.ModelZeta

lemma source_term_norm (s : ℝ) (hs : 0<s) (z : ℂ) (k : ℕ) :
    ‖(s:ℂ)*Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))/
      (1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ))))‖=
      s*Real.exp (-z.re*((k+1:ℕ):ℝ)*s)/(1-Real.exp (-((k+1:ℕ):ℝ)*s)) := by
  have hp : 0<1-Real.exp (-((k+1:ℕ):ℝ)*s) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by
      have hk : 0<((k+1:ℕ):ℝ) := by positivity
      nlinarith))
  have he : (1:ℂ)-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ)))=
      ((1-Real.exp (-((k+1:ℕ):ℝ)*s):ℝ):ℂ) := by
    push_cast
    congr 2
    ring
  rw [he,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

lemma source_term_norm_bound (sigma s : ℝ) (_hsigma : 0<sigma) (hs : 0<s)
    (z : ℂ) (hz : sigma≤z.re) (k : ℕ) :
    ‖(s:ℂ)*Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))/
      (1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ))))‖ ≤
      (s+1/((k+1:ℕ):ℝ))*(Real.exp (-sigma*s))^(k+1) := by
  rw [source_term_norm s hs z k]
  have hk : 0<((k+1:ℕ):ℝ) := by positivity
  have hden : 0<1-Real.exp (-((k+1:ℕ):ℝ)*s) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hexp : Real.exp (-z.re*((k+1:ℕ):ℝ)*s) ≤
      (Real.exp (-sigma*s))^(k+1) := by
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hm := mul_nonneg (sub_nonneg.mpr hz) (mul_pos hk hs).le
    nlinarith
  calc
    _ = (s/(1-Real.exp (-((k+1:ℕ):ℝ)*s)))*
      Real.exp (-z.re*((k+1:ℕ):ℝ)*s) := by ring
    _ ≤ (s/(1-Real.exp (-((k+1:ℕ):ℝ)*s)))*(Real.exp (-sigma*s))^(k+1) :=
      mul_le_mul_of_nonneg_left hexp (div_nonneg hs.le hden.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (repetition_reciprocal_bound s hs k) (by positivity)

/-- The full actual waist series, not a finite-repetition surrogate. -/
theorem waist_series_logarithmic_bound (sigma S s : ℝ) (hsigma : 0<sigma)
    (hs : 0<s) (hS : s≤S) (z : ℂ) (hz : sigma≤z.re) :
    ‖waistLogSeries s z‖ ≤ waistLogConstant sigma S*(1+|Real.log s|) := by
  have hq0 : 0≤Real.exp (-sigma*s) := (Real.exp_pos _).le
  have hq1 : Real.exp (-sigma*s)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum := logarithmic_majorant_sum s (Real.exp (-sigma*s)) hq0 hq1
  have hnorm := hsum.summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>source_term_norm_bound sigma s hsigma hs z hz k)
  have hle := hnorm.tsum_le_tsum (fun k=>source_term_norm_bound sigma s hsigma hs z hz k)
    hsum.summable
  have habs := norm_tsum_le_tsum_norm hnorm
  unfold waistLogSeries
  rw [norm_mul]
  norm_num only [norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (habs.trans hle) (by norm_num : (0:ℝ)≤2)).trans
  rw [hsum.tsum_eq]
  exact logarithmic_scalar_bound sigma S s hsigma hs hS

/-- Exact source compact-half-plane logarithmic bound, with no restriction on
S. Its constant is explicit and independent of s and imaginary part of z. -/
theorem waist_logDeriv_uniform_logarithmic (sigma S : ℝ) (hsigma : 0<sigma) :
    ∃C:ℝ,0<C ∧ ∀s:ℝ,0<s→s≤S→∀z:ℂ,sigma≤z.re→
      ‖logDeriv (waistFactor s) z‖ ≤ C*(1+|Real.log s|) := by
  refine ⟨waistLogConstant sigma S,waist_log_constant_pos sigma S hsigma,?_⟩
  intro s hs hS z hz
  rw [waist_logDeriv_eq_source_series s hs z (show z∈rightHalfPlane 0 from hsigma.trans_le hz)]
  exact waist_series_logarithmic_bound sigma S s hsigma hs hS z hz

end WP.V5.Spectral.WaistLog
