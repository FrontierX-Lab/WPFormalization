import Papers.WP.Proof.Analysis.Painleve.Borel.BorelCubicBound
import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceODE

/-! A quantitative fourth-order decay estimate for the actual Laplace solution
on its convergence half-plane. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma realNatPow_exp_integral (n : ℕ) {δ : ℝ} (hδ : 0<δ) :
    (∫ t : ℝ in Ioi 0, t^n*Real.exp (-δ*t))=(n.factorial:ℝ)/δ^(n+1) := by
  have he := complexExp_monomial_moment n (a := (δ:ℂ)) (by simpa using hδ)
  have hc : (∫ t : ℝ in Ioi 0, ((t^n*Real.exp (-δ*t):ℝ):ℂ))=
      (((n.factorial:ℝ)/δ^(n+1):ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast] using he
  rw [integral_complex_ofReal] at hc
  exact Complex.ofReal_injective hc

lemma nativeLaplaceIntegrand_cubic_bound {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (x : ℂ) (t : ℝ) (ht : 0≤t) :
    ‖nativeLaplaceIntegrand 0 u x t‖≤rayCubicConstant u*t^3*
      Real.exp (-((x*u).re-rayVolterraWeight (2/|u.im|))*t) := by
  rw [nativeLaplaceIntegrand_zero_rewrite, norm_mul, norm_mul, hunit, mul_one, Complex.norm_exp]
  have hexp : (-(x*u)*(t:ℂ)).re = -(x*u).re*t := by simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hexp]
  calc
    _ ≤ Real.exp (-(x*u).re*t)*(rayCubicConstant u*t^3*
        Real.exp (rayVolterraWeight (2/|u.im|)*t)) :=
      mul_le_mul_of_nonneg_left (slitBorelH_unitRay_cubic_exp_bound hunit him t ht) (Real.exp_pos _).le
    _ = (rayCubicConstant u*t^3)*(Real.exp (-(x*u).re*t)*
        Real.exp (rayVolterraWeight (2/|u.im|)*t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

lemma nativeLaplace_fourth_order_bound {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    ‖nativeLaplace u x‖≤6*rayCubicConstant u/
      ((x*u).re-rayVolterraWeight (2/|u.im|))^4 := by
  have hδ : 0<(x*u).re-rayVolterraWeight (2/|u.im|) := sub_pos.mpr hx
  have hb := (integrableOn_natPow_exp_neg_mul 3 hδ).const_mul (rayCubicConstant u)
  have hi := (nativeLaplaceMoment_integrable 0 hunit him hx).norm
  calc
    ‖nativeLaplace u x‖ ≤ ∫ t : ℝ in Ioi 0, ‖nativeLaplaceIntegrand 0 u x t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi 0, rayCubicConstant u*
        (t^3*Real.exp (-((x*u).re-rayVolterraWeight (2/|u.im|))*t)) := by
      apply integral_mono_ae hi hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [mul_assoc] using nativeLaplaceIntegrand_cubic_bound hunit him x t ht.le
    _ = _ := by rw [integral_const_mul, realNatPow_exp_integral 3 hδ]; norm_num; ring

end WP.Analysis.PainleveBorel
