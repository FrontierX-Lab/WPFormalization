import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicRealDamping
/-! A proved uniform real central Fourier estimate from elementary cubic,
fourth-real and damping bounds. Actual tilted producers discharge them. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP.Analysis WP.V5.FoundationsHarmonicGaussianProof

lemma uniform_real_central_error (c B D3 D4:ℝ) (hc:0 < c) (hB:0 < B)
    (hD3:0 < D3) (hD4:0 < D4) :
    ∃ δ C β:ℝ,0 < δ ∧ 0 < C ∧ 0 < β ∧ ∀v:ℝ,∀f:ℝ→ℂ,
      c ≤ v → v ≤ B →
      (∀u:ℝ,|u| ≤ 1 → ‖f u‖ ≤ Real.exp (-(c/8)*u^2)) →
      (∀u:ℝ,‖f u-(1-(v:ℂ)/2*(u:ℂ)^2)‖ ≤ D3*|u|^3) →
      (∀u:ℝ,|(f u).re-(1-v/2*u^2)| ≤ D4*|u|^4) →
      ∀h:ℕ,4 ≤ h → ∀t:ℝ,|t/Real.sqrt (h:ℝ)| ≤ δ →
        |(f (t/Real.sqrt (h:ℝ))^h).re-Real.exp (-v/2*t^2)| ≤
          C/(h:ℝ)*(|t|^4+|t|^6)*Real.exp (-β*t^2) := by
  let δ := min 1 (1/B)
  let A := D3+B^2/4
  let D := D4+B^2/4
  let β := min (c/8) (c/2)
  let C := A^2+D+1
  have hδ : 0 < δ := by dsimp [δ];positivity
  have hD : 0 < D := by dsimp [D];positivity
  have hβ : 0 < β := by dsimp [β];positivity
  refine ⟨δ,C,β/2,hδ,by dsimp [C];positivity,by positivity,?_⟩
  intro v f hcv hvB hNorm hCubic hFourth h hh t ht
  let u := t/Real.sqrt (h:ℝ)
  let y := Real.exp (-v/2*u^2)
  let R := Real.exp (-β*u^2)
  have hv : 0 ≤ v := (hc.trans_le hcv).le
  have hu1 : |u| ≤ 1 := ht.trans (min_le_left _ _)
  have huB : B*|u| ≤ 1 := by
    have he := ht.trans (min_le_right _ _)
    nlinarith [(le_div_iff₀ hB).mp he]
  have hComplex : ‖f u-(y:ℂ)‖ ≤ A*|u|^3 := by
    have he := real_gaussian_quadratic_error v B u hv hvB hB hu1 huB
    have hrev : ‖(1-(v:ℂ)/2*(u:ℂ)^2)-Complex.exp (-(v:ℂ)/2*(u:ℂ)^2)‖ ≤ (B^2/4)*|u|^3 :=
      (norm_sub_rev _ _).trans_le he
    have htri := norm_sub_le_norm_sub_add_norm_sub (f u) (1-(v:ℂ)/2*(u:ℂ)^2)
      (Complex.exp (-(v:ℂ)/2*(u:ℂ)^2))
    rw [complex_gaussian_ofReal] at hrev htri
    dsimp [A,y]
    nlinarith [hCubic u]
  have hReal : |(f u).re-y| ≤ D*|u|^4 := by
    have he := real_gaussian_quartic_error v B u hv hvB hu1 huB
    have htri := abs_sub_le (f u).re (1-v/2*u^2) (Real.exp (-v/2*u^2))
    rw [abs_sub_comm (1-v/2*u^2)] at htri
    dsimp [D,y]
    nlinarith [hFourth u]
  have hr : 0 < Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))
  have hhn : (h:ℝ)≠0 := by exact_mod_cast (show h≠0 by omega)
  have hRn : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hxn : ‖f u‖ ≤ R := by
    apply (hNorm u hu1).trans
    apply Real.exp_le_exp.mpr
    have hb : β ≤ c/8 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]
  have hyn : y ≤ R := by
    apply Real.exp_le_exp.mpr
    have hb : β ≤ c/2 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u),mul_le_mul_of_nonneg_right hcv (sq_nonneg u)]
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hpow := real_power_cancellation_h (f u) y R hy0 hRn hR1 hxn hyn h (by omega)
  have hpow' : |(f u^h).re-y^h| ≤ R^(h-2)*((h:ℝ)^2*(A*|u|^3)^2+(h:ℝ)*(D*|u|^4)) := by
    apply hpow.trans
    have hE2 := pow_le_pow_left₀ (norm_nonneg _) hComplex 2
    have h1 := mul_le_mul_of_nonneg_left hE2 (show 0 ≤ (h:ℝ)^2*R^(h-2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hReal (show 0 ≤ (h:ℝ)*R^(h-2) by positivity)
    convert add_le_add h1 h2 using 1;ring
  have hscale : (h:ℝ)^2*(A*|u|^3)^2+(h:ℝ)*(D*|u|^4)=(A^2*|t|^6+D*|t|^4)/(h:ℝ) := by
    dsimp [u]
    rw [abs_div,abs_of_pos hr]
    have hrs : Real.sqrt (h:ℝ)^2=(h:ℝ) := Real.sq_sqrt (by positivity)
    rw [←hrs,Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
  have hyh : y^h=Real.exp (-v/2*t^2) := by
    dsimp [y]
    rw [←Real.exp_nat_mul]
    congr 1
    have he := nat_mul_scaled_quadratic h (by omega) t
    change (h:ℝ)*u^2=t^2 at he
    calc
      (h:ℝ)*(-v/2*u^2)=(-v/2)*((h:ℝ)*u^2) := by ring
      _ = -v/2*t^2 := by rw [he]
  rw [hscale,hyh] at hpow'
  refine hpow'.trans ?_
  have hdecay := radial_power_decay β t hβ h hh
  change R^(h-2) ≤ _ at hdecay
  have hcoef : (A^2*|t|^6+D*|t|^4)/(h:ℝ) ≤ C/(h:ℝ)*(|t|^4+|t|^6) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (by exact_mod_cast (show 0 < h by omega) : (0:ℝ) < h)).mpr
    dsimp [C]
    nlinarith [pow_nonneg (abs_nonneg t) 4,pow_nonneg (abs_nonneg t) 6,
      mul_nonneg (sq_nonneg A) (pow_nonneg (abs_nonneg t) 4),mul_nonneg hD.le (pow_nonneg (abs_nonneg t) 6)]
  have he := mul_le_mul hdecay hcoef (by positivity) (Real.exp_pos _).le
  convert he using 1;ring

end WP.V5.FoundationsTiltedSaddleProof
