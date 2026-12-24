import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
open WP.External.PainleveAnalytic

lemma nativeLaplace_real_fourth_order {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hre : 0<u.re) :
    ∃ C R : ℝ, 0<C ∧ 0<R ∧ ∀ ξ : ℝ, R≤ξ →
      (ξ:ℂ)∈nativeLaplaceDomain u ∧ ‖nativeLaplace u (ξ:ℂ)‖≤C*Real.rpow ξ (-4) := by
  let b := rayVolterraWeight (2/|u.im|)
  have hb : 0<b := by dsimp [b, rayVolterraWeight]; positivity
  let C := 96*rayCubicConstant u/u.re^4
  let R := 2*b/u.re+1
  have hC : 0<C := by dsimp [C]; exact div_pos (mul_pos (by norm_num) (rayCubicConstant_pos him)) (pow_pos hre _)
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨C,R,hC,hR,?_⟩
  intro ξ hξ
  have hξ0 : 0<ξ := hR.trans_le hξ
  have hprod : 2*b+u.re≤ξ*u.re := by
    have hh := mul_le_mul_of_nonneg_right hξ hre.le
    dsimp [R] at hh
    rw [add_mul, div_mul_cancel₀ _ hre.ne', one_mul] at hh
    exact hh
  have hδ : 0<ξ*u.re-b := by linarith
  have hdom : (ξ:ℂ)∈nativeLaplaceDomain u := by
    change b<((ξ:ℂ)*u).re
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      (sub_pos.mp hδ)
  refine ⟨hdom, (nativeLaplace_fourth_order_bound hunit him hdom).trans ?_⟩
  have hhalf : ξ*u.re/2≤ξ*u.re-b := by linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤ξ*u.re/2) hhalf 4
  have hnum : 0≤6*rayCubicConstant u := mul_nonneg (by norm_num) (rayCubicConstant_pos him).le
  have hsmall : 0<(ξ*u.re/2)^4 := by positivity
  have hdiv := div_le_div_of_nonneg_left hnum hsmall hp
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply hdiv.trans_eq
  dsimp [C]
  rw [show (-4:ℝ)=-(4:ℝ) by norm_num, Real.rpow_neg hξ0.le, show (4:ℝ)=(4:ℕ) by norm_num,
    Real.rpow_natCast]
  field_simp
  ring

/-- Every original allowed fixed off-ray angle yields a true Laplace solution
with fourth-order decay on the positive real axis. No all-solution assertion. -/
theorem laplaceAlong_real_fourth_order (φ : ℝ) (hφ : 0 < |φ|) (hφpi : |φ|<Real.pi/2) :
    ∃ C R : ℝ, 0<C ∧ 0<R ∧ ∀ ξ : ℝ, R≤ξ →
      ‖laplaceAlong slitBorelH φ ξ‖≤C*Real.rpow ξ (-4) := by
  let u : ℂ := Complex.exp (Complex.I*(φ:ℂ))
  have hunit : ‖u‖=1 := by simp [u, Complex.norm_exp, Complex.mul_re]
  have him : u.im≠0 := by
    have hlt : |φ|<Real.pi := hφpi.trans (by linarith [Real.pi_pos])
    have hn : Real.sin φ≠0 := by
      rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
      exact abs_pos.mp hφ
    simpa [u, Complex.exp_im, Complex.mul_re, Complex.mul_im] using hn
  have hre : 0<u.re := by
    simpa [u, Complex.exp_re, Complex.mul_re, Complex.mul_im] using
      Real.cos_pos_of_mem_Ioo (abs_lt.mp hφpi)
  obtain ⟨C,R,hC,hR,he⟩ := nativeLaplace_real_fourth_order hunit him hre
  refine ⟨C,R,hC,hR,?_⟩
  intro ξ hξ
  simpa only [u, nativeLaplace_eq_original] using (he ξ hξ).2

end WP.Analysis.PainleveBorel
