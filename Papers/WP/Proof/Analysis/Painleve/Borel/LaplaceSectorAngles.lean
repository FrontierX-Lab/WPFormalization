import Papers.WP.Proof.Analysis.Painleve.Borel.NativeLaplaceGluing

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
open WP.External.PainleveAnalytic

lemma cos_ge_sin_of_margin {δ a : ℝ} (hδ : 0≤δ) (ha : |a|≤Real.pi/2-δ) :
    Real.sin δ≤Real.cos a := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a)
    (show Real.pi/2-δ≤Real.pi by linarith [Real.pi_pos]) ha
  simpa only [Real.cos_pi_div_two_sub, Real.cos_abs] using hc

lemma complexPhase_norm (φ : ℝ) : ‖Complex.exp (Complex.I*(φ:ℂ))‖=1 := by
  simp [Complex.norm_exp, Complex.mul_re]

lemma complexPhase_im (φ : ℝ) : (Complex.exp (Complex.I*(φ:ℂ))).im=Real.sin φ := by
  simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]

lemma ray_complexPhase_product_re (φ ψ t : ℝ) :
    (ray φ t*Complex.exp (Complex.I*(ψ:ℂ))).re=t*Real.cos (φ+ψ) := by
  simp only [ray, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_re, Complex.exp_im]
  simp only [zero_mul, mul_zero, sub_zero, one_mul, add_zero, Real.exp_zero]
  simp only [Real.cos_add, Real.cos_zero, Real.sin_zero]
  ring_nf

lemma signed_small_phase_positive {σ δ : ℝ} (hσ : |σ|=1) (hδ : 0<δ) (hδpi : δ<Real.pi) :
    0<σ*(Complex.exp (Complex.I*((σ*δ:ℝ):ℂ))).im := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hδpi
  rw [complexPhase_im]
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hσ with h | h
  · simp only [h, one_mul]
    exact hs
  · simp only [h, neg_one_mul, Real.sin_neg, neg_neg]
    exact hs

lemma ray_small_phase_product_re_lower {σ ε φ t : ℝ} (hσ : |σ|=1)
    (hε : 0<ε) (hφ : |φ|≤Real.pi/2-ε) (ht : 0≤t) :
    t*Real.sin (ε/2)≤(ray φ t*Complex.exp (Complex.I*((σ*(ε/2):ℝ):ℂ))).re := by
  rw [ray_complexPhase_product_re]
  apply mul_le_mul_of_nonneg_left _ ht
  apply cos_ge_sin_of_margin (half_pos hε).le
  calc
    |φ+σ*(ε/2)| ≤ |φ|+|σ*(ε/2)| := abs_add_le _ _
    _ = |φ|+ε/2 := by rw [abs_mul, hσ, one_mul, abs_of_pos (half_pos hε)]
    _ ≤ Real.pi/2-ε/2 := by linarith

end WP.Analysis.PainleveBorel
