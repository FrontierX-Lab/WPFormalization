import Papers.WP.Proof.Analysis.Painleve.NativeBorelTaylorBound
import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

/-- The actual inverse-power polynomial obtained by integrating the actual
Borel Taylor polynomial term by term. -/
def nativeTaylorPolynomial (M : ℕ) (x : ℂ) : ℂ :=
  ∑ n ∈ Finset.range M, (coefficient n : ℂ) * (n.factorial : ℂ) / x^(n+1)

lemma nativeTaylorPolynomial_zero (x : ℂ) : nativeTaylorPolynomial 0 x = 0 := by
  simp only [nativeTaylorPolynomial, Finset.range_zero, Finset.sum_empty]

/-- The first nonzero integrated coefficient has precisely the original
native normalization; no PI coefficient identification is presupposed. -/
lemma nativeTaylorPolynomial_four (x : ℂ) :
    nativeTaylorPolynomial 4 x = -(392/625 : ℂ)/x^4 := by
  rcases coefficient_initial with ⟨h1,h2,h3⟩
  norm_num [nativeTaylorPolynomial, Finset.sum_range_succ, coefficient_zero, h1, h2, h3]

def nativeTaylorIntegrand (M : ℕ) (u x : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(x*u)*(t : ℂ)) * borelTaylorPolynomial M ((t : ℂ)*u) * u

lemma nativeTaylorIntegrand_eq_sum (M : ℕ) (u x : ℂ) (t : ℝ) :
    nativeTaylorIntegrand M u x t =
      ∑ n ∈ Finset.range M, ((coefficient n : ℂ)*u^(n+1)) *
        ((t : ℂ)^n * Complex.exp (-(x*u)*(t : ℂ))) := by
  unfold nativeTaylorIntegrand borelTaylorPolynomial
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow, pow_succ]
  ring

lemma nativeTaylorIntegrand_integrable (M : ℕ) (u x : ℂ) (hx : 0 < (x*u).re) :
    IntegrableOn (nativeTaylorIntegrand M u x) (Ioi 0) := by
  change IntegrableOn (fun t => nativeTaylorIntegrand M u x t) (Ioi 0)
  simp_rw [nativeTaylorIntegrand_eq_sum]
  apply integrable_finsetSum
  intro n _
  exact (complexNatPow_exp_integrable n hx).const_mul _

lemma nativeTaylorIntegrand_integral (M : ℕ) {u x : ℂ}
    (hu : u ≠ 0) (hx : 0 < (x*u).re) :
    (∫ t : ℝ in Ioi 0, nativeTaylorIntegrand M u x t) = nativeTaylorPolynomial M x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  simp_rw [nativeTaylorIntegrand_eq_sum]
  rw [integral_finsetSum]
  · unfold nativeTaylorPolynomial
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul, complexExp_monomial_moment n hx, mul_pow]
    field_simp
  · intro n _
    exact (complexNatPow_exp_integrable n hx).const_mul _

lemma nativeLaplace_taylor_difference (M : ℕ) {u x : ℂ} (hu : ‖u‖ = 1)
    (him : u.im ≠ 0) (hx : x ∈ nativeLaplaceDomain u) :
    nativeLaplace u x - nativeTaylorPolynomial M x =
      ∫ t : ℝ in Ioi 0,
        Complex.exp (-(x*u)*(t : ℂ)) *
          (slitBorelH ((t : ℂ)*u) - borelTaylorPolynomial M ((t : ℂ)*u)) * u := by
  have hb : 0 < rayVolterraWeight (2/|u.im|) := by unfold rayVolterraWeight; positivity
  have hre : 0 < (x*u).re := hb.trans hx
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [← nativeTaylorIntegrand_integral M hu0 hre]
  unfold nativeLaplace nativeLaplaceMoment
  rw [← integral_sub (nativeLaplaceMoment_integrable 0 hu him hx)
    (nativeTaylorIntegrand_integrable M u x hre)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [nativeLaplaceIntegrand_zero_rewrite]
  unfold nativeTaylorIntegrand
  ring

lemma nativeLaplace_taylor_integrand_bound (M : ℕ) {u : ℂ} (hu : ‖u‖ = 1)
    (him : u.im ≠ 0) (x : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (-(x*u)*(t : ℂ)) *
        (slitBorelH ((t : ℂ)*u) - borelTaylorPolynomial M ((t : ℂ)*u)) * u‖ ≤
      rayTaylorConstant u M * t^M *
        Real.exp (-((x*u).re-rayVolterraWeight (2/|u.im|))*t) := by
  rw [norm_mul, norm_mul, hu, mul_one, Complex.norm_exp]
  have he : (-(x*u)*(t : ℂ)).re = -(x*u).re*t := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  calc
    _ ≤ Real.exp (-(x*u).re*t) * (rayTaylorConstant u M * t^M *
        Real.exp (rayVolterraWeight (2/|u.im|)*t)) :=
      mul_le_mul_of_nonneg_left (slitBorelH_unitRay_taylor_exp_bound M hu him t ht)
        (Real.exp_pos _).le
    _ = (rayTaylorConstant u M * t^M) *
        (Real.exp (-(x*u).re*t) * Real.exp (rayVolterraWeight (2/|u.im|)*t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Fixed-order Watson estimate for the original complex Laplace integral,
with its actual Borel coefficients and exact complex powers. -/
theorem nativeLaplace_watson_bound (M : ℕ) {u x : ℂ} (hu : ‖u‖ = 1)
    (him : u.im ≠ 0) (hx : x ∈ nativeLaplaceDomain u) :
    ‖nativeLaplace u x - nativeTaylorPolynomial M x‖ ≤
      rayTaylorConstant u M * (M.factorial : ℝ) /
        ((x*u).re-rayVolterraWeight (2/|u.im|))^(M+1) := by
  have hd : 0 < (x*u).re-rayVolterraWeight (2/|u.im|) := sub_pos.mpr hx
  have hm := (integrableOn_natPow_exp_neg_mul M hd).const_mul (rayTaylorConstant u M)
  have hre : 0 < (x*u).re := by
    have hb : 0 < rayVolterraWeight (2/|u.im|) := by unfold rayVolterraWeight; positivity
    exact hb.trans hx
  have hi := ((nativeLaplaceMoment_integrable 0 hu him hx).sub
    (nativeTaylorIntegrand_integrable M u x hre)).norm
  rw [nativeLaplace_taylor_difference M hu him hx]
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, ‖Complex.exp (-(x*u)*(t : ℂ)) *
          (slitBorelH ((t : ℂ)*u) - borelTaylorPolynomial M ((t : ℂ)*u)) * u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi 0, rayTaylorConstant u M *
        (t^M * Real.exp (-((x*u).re-rayVolterraWeight (2/|u.im|))*t)) := by
      apply integral_mono_ae
      · convert hi using 1
        funext t
        dsimp only [Pi.sub_apply]
        rw [nativeLaplaceIntegrand_zero_rewrite]
        unfold nativeTaylorIntegrand
        congr 1
        ring
      · exact hm
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa only [mul_assoc] using nativeLaplace_taylor_integrand_bound M hu him x t ht.le
    _ = _ := by rw [integral_const_mul, realNatPow_exp_integral M hd]; ring

end WP.Analysis.PainleveBorel
