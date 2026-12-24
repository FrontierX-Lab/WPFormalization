import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicQuarticGaussian
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.RealPowerCancellation
/-! A real, rather than full complex, h^-1 damped central Fourier error. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set

lemma real_power_cancellation_h (x:ℂ) (y R:ℝ) (hy0:0≤y) (hR:0≤R) (hR1:R≤1)
    (hx:‖x‖≤R) (hy:y≤R) (h:ℕ) (hh:2≤h) :
    |(x^h).re-y^h|≤(h:ℝ)^2*R^(h-2)*‖x-(y:ℂ)‖^2+
      (h:ℝ)*R^(h-2)*|x.re-y| := by
  have he := real_power_cancellation x y R hy0 hR hx hy (h-2)
  rw [show h-2+2=h by omega,show h-2+1=h-1 by omega] at he
  refine he.trans (add_le_add le_rfl ?_)
  have hp : R^(h-1)≤R^(h-2) := pow_le_pow_of_le_one hR hR1 (by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg h)) (abs_nonneg _)

lemma radial_power_decay (β t:ℝ) (hβ:0<β) (h:ℕ) (hh:4≤h) :
    (Real.exp (-β*(t/Real.sqrt (h:ℝ))^2))^(h-2)≤Real.exp (-(β/2)*t^2) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hcast : (h:ℝ)/2≤((h-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤h),Nat.cast_ofNat]
    have hhR : (4:ℝ)≤h := by exact_mod_cast hh
    linarith
  have hm := mul_le_mul_of_nonneg_right hcast (mul_nonneg hβ.le (sq_nonneg (t/Real.sqrt (h:ℝ))))
  have hs := nat_mul_scaled_quadratic h (by omega) t
  nlinarith

lemma harmonic_real_central_damped_error :
    ∃δ C β:ℝ,0<δ ∧ 0<C ∧ 0<β ∧
      ∀Y∈Icc (0:ℝ) y₀,∀h:ℕ,4≤h → ∀t:ℝ,|t/Real.sqrt (h:ℝ)|≤δ →
        |(centeredHarmonic Y ((t/Real.sqrt (h:ℝ):ℝ):ℂ)^h).re-
          (harmonicGaussianKernel Y t).re|≤
            C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2) := by
  obtain ⟨δA,A,hδA,hA,hcomplex⟩ := centeredHarmonic_uniform_gaussian_error
  obtain ⟨δD,D,hδD,hD,hreal⟩ := centeredHarmonic_real_gaussian_quartic
  obtain ⟨δR,β0,hδR,hβ0,hnorm⟩ := centeredHarmonic_uniform_gaussian_bound
  obtain ⟨c,B,s,hc,hB,hs,hvariance⟩ := harmonic_uniform_bounds
  let β := min β0 (c/2)
  have hβ : 0<β := lt_min hβ0 (by positivity)
  let C := A^2+D+1
  refine ⟨min δA (min δD δR),C,β/2,by positivity,by dsimp [C];positivity,by positivity,?_⟩
  intro Y hY h hh t ht
  let u : ℝ := t/Real.sqrt (h:ℝ)
  let y : ℝ := Real.exp (-harmonicVariance Y/2*u^2)
  let R : ℝ := Real.exp (-β*u^2)
  have hr : 0<Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<h by omega))
  have hhn : (h:ℝ)≠0 := by exact_mod_cast (show h≠0 by omega)
  have hRn : 0≤R := (Real.exp_pos _).le
  have hR1 : R≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hxn : ‖centeredHarmonic Y u‖≤R := by
    apply (hnorm Y hY u (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
    apply Real.exp_le_exp.mpr
    have hb := min_le_left β0 (c/2)
    dsimp [R,β]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]
  have hyn : y≤R := by
    apply Real.exp_le_exp.mpr
    have hb : β≤c/2 := min_le_right _ _
    have hv : c≤harmonicVariance Y := (hvariance Y hY).2.2.1
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u),mul_le_mul_of_nonneg_right hv (sq_nonneg u)]
  have hy0 : 0≤y := (Real.exp_pos _).le
  have hxE : ‖centeredHarmonic Y u-(y:ℂ)‖≤A*|u|^3 := by
    have he := hcomplex Y hY u (ht.trans (min_le_left _ _))
    rwa [complex_gaussian_ofReal] at he
  have hxR : |(centeredHarmonic Y u).re-y|≤D*|u|^4 :=
    hreal Y hY u (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpow := real_power_cancellation_h (centeredHarmonic Y u) y R hy0 hRn hR1 hxn hyn h (by omega)
  have hpow' : |(centeredHarmonic Y u^h).re-y^h|≤
      R^(h-2)*((h:ℝ)^2*(A*|u|^3)^2+(h:ℝ)*(D*|u|^4)) := by
    apply hpow.trans
    have hE2 := pow_le_pow_left₀ (norm_nonneg _) hxE 2
    have h1 := mul_le_mul_of_nonneg_left hE2 (show 0≤(h:ℝ)^2*R^(h-2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hxR (show 0≤(h:ℝ)*R^(h-2) by positivity)
    convert add_le_add h1 h2 using 1; ring
  have hscale : (h:ℝ)^2*(A*|u|^3)^2+(h:ℝ)*(D*|u|^4)=
      (A^2*|t|^6+D*|t|^4)/(h:ℝ) := by
    dsimp [u]
    rw [abs_div,abs_of_pos hr]
    have hrs : Real.sqrt (h:ℝ)^2=(h:ℝ) := Real.sq_sqrt (by positivity)
    rw [← hrs,Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
  have hyh : y^h=Real.exp (-harmonicVariance Y/2*t^2) := by
    dsimp [y]
    rw [← Real.exp_nat_mul]
    congr 1
    have he := nat_mul_scaled_quadratic h (by omega) t
    calc
      (h:ℝ)*(-harmonicVariance Y/2*u^2)=(-harmonicVariance Y/2)*((h:ℝ)*u^2) := by ring
      _= -harmonicVariance Y/2*t^2 := by rw [he]
  have hG : (harmonicGaussianKernel Y t).re=Real.exp (-harmonicVariance Y/2*t^2) := by
    change (Complex.exp (-(harmonicVariance Y:ℂ)/2*(t:ℂ)^2)).re=Real.exp (-harmonicVariance Y/2*t^2)
    rw [complex_gaussian_ofReal,Complex.ofReal_re]
  rw [hscale,hyh,← hG] at hpow'
  refine hpow'.trans ?_
  have hdecay := radial_power_decay β t hβ h hh
  change R^(h-2)≤_ at hdecay
  have hcoef : (A^2*|t|^6+D*|t|^4)/(h:ℝ)≤C/(h:ℝ)*(|t|^4+|t|^6) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast (show 0<h by omega) : (0:ℝ)<h)).mpr
    dsimp [C]
    nlinarith [pow_nonneg (abs_nonneg t) 4,pow_nonneg (abs_nonneg t) 6,
      mul_nonneg (sq_nonneg A) (pow_nonneg (abs_nonneg t) 4),
      mul_nonneg hD.le (pow_nonneg (abs_nonneg t) 6)]
  have he := mul_le_mul hdecay hcoef (by positivity) (Real.exp_pos _).le
  convert he using 1; ring

end WP.V5.FoundationsHarmonicGaussianProof
