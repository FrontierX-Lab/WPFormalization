import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.WaistProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelZeta
open Complex Set Filter
open scoped _root_.Topology

lemma waist_base_factor_hasDerivAt (s : ℝ) (j : ℕ) (z : ℂ) :
    HasDerivAt (waistBaseFactor s j)
      ((s:ℂ)*Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) z := by
  have he := (Complex.hasDerivAt_exp (-((z+(j:ℂ))*(s:ℂ)))).comp z
    ((((hasDerivAt_id z).add_const (j:ℂ)).mul_const (s:ℂ)).neg)
  have hh := (hasDerivAt_const z (1:ℂ)).sub he
  convert hh using 1 <;> first | rfl | (simp only [zero_sub,one_mul];ring)

lemma waist_base_factor_logDeriv (s : ℝ) (j : ℕ) (z : ℂ) :
    logDeriv (waistBaseFactor s j) z=
      (s:ℂ)*Complex.exp (-((z+(j:ℂ))*(s:ℂ)))/(1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) := by
  rw [logDeriv_apply,(waist_base_factor_hasDerivAt s j z).deriv]
  rfl

lemma waist_exponential_norm_le_first (s : ℝ) (hs : 0<s) (j : ℕ) (z : ℂ) :
    ‖Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖≤Real.exp (-z.re*s) := by
  rw [waist_exponential_norm]
  apply Real.exp_le_exp.mpr
  nlinarith [show (0:ℝ)≤(j:ℝ) from Nat.cast_nonneg j]

lemma waist_factor_denominator_lower (s : ℝ) (hs : 0<s) (j : ℕ) (z : ℂ) :
    1-Real.exp (-z.re*s)≤‖waistBaseFactor s j z‖ := by
  calc
    _ ≤ 1-‖Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖ :=
      sub_le_sub_left (waist_exponential_norm_le_first s hs j z) 1
    _ ≤ _ := by simpa only [norm_one,waistBaseFactor] using
      norm_sub_norm_le (1:ℂ) (Complex.exp (-((z+(j:ℂ))*(s:ℂ))))

lemma waist_base_logDeriv_norm_bound (s : ℝ) (hs : 0<s) (j : ℕ) (z : ℂ)
    (hz : z∈rightHalfPlane 0) :
    ‖logDeriv (waistBaseFactor s j) z‖≤
      (s/(1-Real.exp (-z.re*s)))*(Real.exp (-s))^j := by
  have hp : 0<1-Real.exp (-z.re*s) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have h : 0<z.re := hz
    nlinarith
  have hd := waist_factor_denominator_lower s hs j z
  rw [waist_base_factor_logDeriv,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hs]
  calc
    _ ≤ s*(Real.exp (-s))^j/‖1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (waist_exponential_norm_le s hs j z hz) hs.le) (norm_nonneg _)
    _ ≤ s*(Real.exp (-s))^j/(1-Real.exp (-z.re*s)) :=
      div_le_div_of_nonneg_left (by positivity) hp hd
    _ = _ := by ring

lemma waist_base_logDeriv_summable (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) : Summable (fun j:ℕ=>logDeriv (waistBaseFactor s j) z) := by
  have hr : Real.exp (-s)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact ((summable_geometric_of_lt_one (Real.exp_pos (-s)).le hr).mul_left
    (s/(1-Real.exp (-z.re*s)))).of_norm_bounded
      (fun j=>waist_base_logDeriv_norm_bound s hs j z hz)

/-- Genuine derivative of the actual convergent product, not an imposed
series relation or a scalar asymptotic hypothesis. -/
theorem waist_base_logDeriv_eq_tsum (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) :
    logDeriv (waistBaseProduct s) z=
      ∑'j:ℕ,(s:ℂ)*Complex.exp (-((z+(j:ℂ))*(s:ℂ)))/(1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) := by
  have h := logDeriv_tprod_eq_tsum (rightHalfPlane_isOpen 0) hz
    (fun j=>waist_base_factor_ne_zero s hs j z hz)
    (fun j=>by unfold waistBaseFactor;fun_prop)
    (waist_base_logDeriv_summable s hs z hz) (waist_base_locally_uniform s hs)
    (waist_base_ne_zero s hs z hz)
  change logDeriv (waistBaseProduct s) z=_ at h
  rw [h]
  exact tsum_congr (fun j=>waist_base_factor_logDeriv s j z)

/-- Both orientations produce exactly the factor2 in D_s'/D_s. -/
theorem waist_logDeriv_eq_tsum (s : ℝ) (hs : 0<s) (z : ℂ)
    (hz : z∈rightHalfPlane 0) :
    logDeriv (waistFactor s) z=
      2*∑'j:ℕ,(s:ℂ)*Complex.exp (-((z+(j:ℂ))*(s:ℂ)))/(1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))) := by
  have hn : (waistFactor s)=ᶠ[𝓝 z](fun w=>(waistBaseProduct s w)^2) := by
    filter_upwards [(rightHalfPlane_isOpen 0).mem_nhds hz] with w hw
    exact waist_factor_eq_square s hs w hw
  rw [(logDeriv_congr_nhds hn).self_of_nhds,
    logDeriv_fun_pow ((waist_base_differentiableOn s hs) z hz |>.differentiableAt
      ((rightHalfPlane_isOpen 0).mem_nhds hz)),waist_base_logDeriv_eq_tsum s hs z hz]
  norm_num

end WP.V5.Spectral.ModelZeta
