import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicRealFourth
/-! Actual real Gaussian cancellation at one step, fourth order uniformly in Y. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set

lemma real_gaussian_quartic_error (v B t:ℝ) (hv:0≤v) (hvB:v≤B)
    (ht1:|t|≤1) (htB:B*|t|≤1) :
    |Real.exp (-v/2*t^2)-(1-v/2*t^2)|≤(B^2/4)*|t|^4 := by
  let x : ℂ := -(v:ℂ)/2*(t:ℂ)^2
  have hxn : ‖x‖=v/2*|t|^2 := by
    dsimp [x]
    simp only [norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
    norm_num
  have hx : ‖x‖≤1 := by
    rw [hxn,sq_abs]
    nlinarith [variance_quadratic_small v B t hv hvB ht1 htB]
  have he := Complex.norm_exp_sub_one_sub_id_le hx
  have hxx : ‖x‖^2≤(B^2/4)*|t|^4 := by
    rw [hxn]
    have hv2 : v^2≤B^2 := pow_le_pow_left₀ hv hvB 2
    nlinarith [mul_le_mul_of_nonneg_right hv2 (pow_nonneg (abs_nonneg t) 4)]
  have hc : x=((-v/2*t^2:ℝ):ℂ) := by dsimp [x];push_cast;ring
  have hid : Complex.exp x-1-x=((Real.exp (-v/2*t^2)-(1-v/2*t^2):ℝ):ℂ) := by
    rw [hc,← Complex.ofReal_exp]
    push_cast
    ring
  rw [hid,Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans hxx

lemma centeredHarmonic_real_gaussian_quartic :
    ∃δ D:ℝ,0<δ ∧ 0<D ∧ ∀Y∈Icc (0:ℝ) y₀,∀t:ℝ,|t|≤δ →
      |(centeredHarmonic Y t).re-Real.exp (-harmonicVariance Y/2*t^2)|≤D*|t|^4 := by
  obtain ⟨D,hD,hreal⟩ := centeredHarmonic_real_quartic
  obtain ⟨c,B,s,hc,hB,hs,hbound⟩ := harmonic_uniform_bounds
  let δ := min 1 (1/B)
  refine ⟨δ,D+B^2/4,by dsimp [δ];positivity,by positivity,?_⟩
  intro Y hY t ht
  have hv : 0≤harmonicVariance Y := (hc.trans_le (hbound Y hY).2.2.1).le
  have ht1 : |t|≤1 := ht.trans (min_le_left _ _)
  have htB : B*|t|≤1 := by
    have hh := ht.trans (min_le_right _ _)
    nlinarith [(le_div_iff₀ hB).mp hh]
  have he := real_gaussian_quartic_error (harmonicVariance Y) B t hv
    (hbound Y hY).2.2.2.1 ht1 htB
  have hf := hreal Y hY t
  have htri := abs_sub_le ((centeredHarmonic Y t).re) (1-harmonicVariance Y/2*t^2)
    (Real.exp (-harmonicVariance Y/2*t^2))
  rw [abs_sub_comm (1-harmonicVariance Y/2*t^2)] at htri
  nlinarith

lemma complex_gaussian_ofReal (v t:ℝ) :
    Complex.exp (-(v:ℂ)/2*(t:ℂ)^2)=(Real.exp (-v/2*t^2):ℂ) := by
  rw [show -(v:ℂ)/2*(t:ℂ)^2=((-v/2*t^2:ℝ):ℂ) by push_cast;ring,← Complex.ofReal_exp]

end WP.V5.FoundationsHarmonicGaussianProof
