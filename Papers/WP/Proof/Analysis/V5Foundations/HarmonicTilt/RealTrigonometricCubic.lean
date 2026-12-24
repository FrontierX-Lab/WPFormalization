import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.RealCosineFourth
/-! Global real-axis cubic Taylor bounds, proved with Mathlib's Taylor
remainder. They give a direct moment proof for the tilted characteristic. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open Set

lemma real_cosine_cubic_bound (x:ℝ) : |Real.cos x-(1-x^2/2)| ≤ |x|^3/2 := by
  by_cases hx:x=0
  · simp [hx]
  have hp : 0 < |x| := abs_pos.mpr hx
  have hzero : (0:ℝ)∈Icc 0 |x| := ⟨le_rfl,hp.le⟩
  have hd : ∀y∈Icc (0:ℝ) |x|,‖iteratedDerivWithin 3 Real.cos (Icc 0 |x|) y‖ ≤ 1 := by
    intro y hy
    rw [Real.iteratedDerivWithin_cos_Icc 3 hp hy,Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one _ _
  have he := taylor_mean_remainder_bound (n:=2) hp.le Real.contDiff_cos.contDiffOn
    (show |x|∈Icc (0:ℝ) |x| from ⟨hp.le,le_rfl⟩) hd
  have hpoly : taylorWithinEval Real.cos 2 (Icc 0 |x|) 0 |x|=1-|x|^2/2 := by
    rw [taylor_within_apply]
    simp_rw [Real.iteratedDerivWithin_cos_Icc _ hp hzero]
    norm_num [Finset.sum_range_succ,iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin]
    ring
  rw [hpoly] at he
  norm_num [Real.norm_eq_abs,Real.cos_abs,sq_abs] at he
  exact he

lemma real_sine_cubic_bound (x:ℝ) : |Real.sin x-x| ≤ |x|^3/2 := by
  by_cases hx:x=0
  · simp [hx]
  have hp : 0 < |x| := abs_pos.mpr hx
  have hzero : (0:ℝ)∈Icc 0 |x| := ⟨le_rfl,hp.le⟩
  have hd : ∀y∈Icc (0:ℝ) |x|,‖iteratedDerivWithin 3 Real.sin (Icc 0 |x|) y‖ ≤ 1 := by
    intro y hy
    rw [Real.iteratedDerivWithin_sin_Icc 3 hp hy,Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one _ _
  have he := taylor_mean_remainder_bound (n:=2) hp.le Real.contDiff_sin.contDiffOn
    (show |x|∈Icc (0:ℝ) |x| from ⟨hp.le,le_rfl⟩) hd
  have hpoly : taylorWithinEval Real.sin 2 (Icc 0 |x|) 0 |x|=|x| := by
    rw [taylor_within_apply]
    simp_rw [Real.iteratedDerivWithin_sin_Icc _ hp hzero]
    norm_num [Finset.sum_range_succ,iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin]
  rw [hpoly] at he
  norm_num only [Real.norm_eq_abs,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat,one_mul,mul_one,sub_zero] at he
  by_cases hx0:0 ≤ x
  · simpa only [abs_of_nonneg hx0] using he
  · have hxneg : x < 0 := lt_of_not_ge hx0
    have hid : Real.sin (-x)- -x=-(Real.sin x-x) := by rw [Real.sin_neg];ring
    rw [abs_of_neg hxneg,hid,abs_neg] at he
    simpa only [abs_of_neg hxneg] using he

lemma complex_unit_exponential_cubic (x:ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖ ≤ |x|^3 := by
  let z := Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)
  have hr : z.re=Real.cos x-(1-x^2/2) := by
    dsimp [z]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.exp_re,←Complex.ofReal_pow]
  have hi : z.im=Real.sin x-x := by
    dsimp [z]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.exp_im,←Complex.ofReal_pow]
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [hr,hi] at hnorm
  have hc := real_cosine_cubic_bound x
  have hs := real_sine_cubic_bound x
  exact hnorm.trans (by linarith)

end WP.V5.FoundationsTiltedSaddleProof
