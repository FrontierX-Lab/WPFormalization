import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceAnalytic
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplacePolynomialMoments

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma nativeLaplaceDomain_mul_re_pos {u x : ℂ} (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) : 0<(x*u).re := by
  have hb : 0<rayVolterraWeight (2/|u.im|) := by
    unfold rayVolterraWeight
    positivity
  exact hb.trans hx

lemma nativeLaplaceDomain_ne_zero {u x : ℂ} (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) : x≠0 := by
  intro he
  have hp := nativeLaplaceDomain_mul_re_pos him hx
  simp [he] at hp

lemma rayPolynomial_exp_integrable (n : ℕ) {u x : ℂ} (hxu : 0<(x*u).re) :
    IntegrableOn (fun t : ℝ => ((t:ℂ)*u)^n*Complex.exp (-x*((t:ℂ)*u))*u) (Ioi 0) := by
  have hi := (complexNatPow_exp_integrable n hxu).mul_const (u^(n+1))
  apply hi.congr
  filter_upwards with t
  rw [show -x*((t:ℂ)*u)=-(x*u)*(t:ℂ) by ring]
  ring

lemma rayPolynomial_exp_integral (n : ℕ) {u x : ℂ} (hu : u≠0) (hxu : 0<(x*u).re) :
    (∫ t : ℝ in Ioi 0, ((t:ℂ)*u)^n*Complex.exp (-x*((t:ℂ)*u))*u)=
      (n.factorial:ℂ)/x^(n+1) := by
  have hx : x≠0 := by intro h; simp [h] at hxu
  calc
    _ = (∫ t : ℝ in Ioi 0, (t:ℂ)^n*Complex.exp (-(x*u)*(t:ℂ)))*u^(n+1) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        dsimp only
        rw [show -x*((t:ℂ)*u)=-(x*u)*(t:ℂ) by ring]
        ring)
    _ = _ := by rw [complexExp_monomial_moment n hxu, mul_pow]; field_simp

lemma nativeLaplace_forcing {u x : ℂ} (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-x*((t:ℂ)*u))*
      ((196/1875:ℂ)*((t:ℂ)*u)^3)*u)=(392/625:ℂ)/x^4 := by
  have hu : u≠0 := by intro h; simp [h] at him
  calc
    _ = (196/1875:ℂ)*(∫ t : ℝ in Ioi 0,
        ((t:ℂ)*u)^3*Complex.exp (-x*((t:ℂ)*u))*u) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by ring)
    _ = _ := by
      rw [rayPolynomial_exp_integral 3 hu (nativeLaplaceDomain_mul_re_pos him hx)]
      norm_num
      ring

end WP.Analysis.PainleveBorel
