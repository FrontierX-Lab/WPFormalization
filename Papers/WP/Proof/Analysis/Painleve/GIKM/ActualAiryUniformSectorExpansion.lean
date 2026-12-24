import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryVerticalContour
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! True Gaussian moments and uniform first-correction estimates for the SAME Airy integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate Nat Interval

def airyGaussianKernel (m : ℕ) (s : ℂ) (v : ℝ) : ℂ :=
  (v : ℂ) ^ m * exp (-s * (v : ℂ) ^ 2)

def airyGaussianMoment (m : ℕ) (s : ℂ) : ℂ := ∫ v : ℝ, airyGaussianKernel m s v

lemma airyGaussianKernel_integrable (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (airyGaussianKernel m s) := by
  have hh : Integrable (fun v : ℝ => v ^ m * Real.exp (-s.re * v ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hs
      (by have := Nat.cast_nonneg (α := ℝ) m; linarith : -1 < (m : ℝ))
  apply hh.norm.mono' (by unfold airyGaussianKernel; fun_prop)
  filter_upwards with v
  simp only [airyGaussianKernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_exp, ← Complex.ofReal_pow, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    abs_of_pos (Real.exp_pos _)]
  exact le_rfl

lemma airyGaussianMoment_zero {s : ℂ} (hs : 0 < s.re) :
    airyGaussianMoment 0 s = (Real.pi / s) ^ (1 / 2 : ℂ) := by
  simpa only [airyGaussianMoment, airyGaussianKernel, pow_zero, one_mul] using
    integral_gaussian_complex hs

lemma airyGaussianKernel_hasDerivAt (m : ℕ) (s : ℂ) (v : ℝ) :
    HasDerivAt (airyGaussianKernel (m + 1) s)
      (((m + 1 : ℕ) : ℂ) * airyGaussianKernel m s v -
        2 * s * airyGaussianKernel (m + 2) s v) v := by
  have he := (((hasDerivAt_id v).ofReal_comp.pow 2).const_mul (-s)).cexp
  have hh := ((hasDerivAt_id v).ofReal_comp.pow (m + 1)).mul he
  apply hh.congr_deriv
  dsimp [airyGaussianKernel]
  simp only [pow_one]
  rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, pow_succ]
  push_cast
  ring

lemma airyGaussianMoment_recurrence (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (2 * s) * airyGaussianMoment (m + 2) s = (m + 1 : ℕ) * airyGaussianMoment m s := by
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable
    (airyGaussianKernel_hasDerivAt m s)
    (((airyGaussianKernel_integrable m hs).const_mul ((m + 1 : ℕ) : ℂ)).sub
      ((airyGaussianKernel_integrable (m + 2) hs).const_mul (2 * s)))
    (airyGaussianKernel_integrable (m + 1) hs)
  rw [integral_sub ((airyGaussianKernel_integrable m hs).const_mul _)
    ((airyGaussianKernel_integrable (m + 2) hs).const_mul _), integral_const_mul,
    integral_const_mul] at hh
  exact (sub_eq_zero.mp hh).symm

lemma airyGaussianMoment_odd (m : ℕ) (s : ℂ) : airyGaussianMoment (2 * m + 1) s = 0 := by
  have he : (fun v : ℝ => airyGaussianKernel (2 * m + 1) s (-v)) =
      fun v : ℝ => -airyGaussianKernel (2 * m + 1) s v := by
    funext v
    simp only [airyGaussianKernel, ofReal_neg, neg_sq]
    rw [(show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_pow]
    ring
  have hh := integral_neg_eq_self (f := airyGaussianKernel (2 * m + 1) s) (volume : Measure ℝ)
  rw [he, integral_neg] at hh
  dsimp [airyGaussianMoment]
  linear_combination -hh / 2

lemma airyGaussianMoment_four {s : ℂ} (hs : 0 < s.re) :
    airyGaussianMoment 4 s = 3 / (4 * s ^ 2) * airyGaussianMoment 0 s := by
  have h0 := airyGaussianMoment_recurrence 0 hs
  have h2 := airyGaussianMoment_recurrence 2 hs
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceAdd, mul_one] at h0 h2
  field_simp
  linear_combination 2 * s * h2 + 3 * h0

lemma airyGaussianMoment_six {s : ℂ} (hs : 0 < s.re) :
    airyGaussianMoment 6 s = 15 / (8 * s ^ 3) * airyGaussianMoment 0 s := by
  have h4 := airyGaussianMoment_recurrence 4 hs
  rw [airyGaussianMoment_four hs] at h4
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h4
  field_simp at h4 ⊢
  linear_combination h4

def airyOscExp (t : ℝ) : ℂ := exp (-(t : ℂ) * I)

def airyOscPoly (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (-I) ^ k * (t : ℂ) ^ k / ((Nat.factorial k) : ℂ)

lemma airyOscExp_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n airyOscExp :=
  ((Complex.ofRealCLM.contDiff.neg).mul (contDiff_const (c := I))).cexp

lemma airyOscExp_hasDerivAt (t : ℝ) :
    HasDerivAt airyOscExp (-I * airyOscExp t) t := by
  have hh := ((hasDerivAt_id t).ofReal_comp.neg.mul_const I).cexp
  convert! hh using 1
  simp only [airyOscExp, id, Pi.neg_apply, ofReal_one]
  ring

lemma airyOscExp_iteratedDeriv (n : ℕ) :
    iteratedDeriv n airyOscExp = fun t : ℝ => (-I) ^ n * airyOscExp t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hh := (airyOscExp_hasDerivAt t).const_mul ((-I) ^ n)
    exact (hh.congr_deriv (by rw [pow_succ]; ring)).deriv

lemma airyOscExp_iteratedDeriv_norm (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n airyOscExp t‖ = 1 := by
  rw [airyOscExp_iteratedDeriv]
  simp only [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul, airyOscExp]
  simpa only [ofReal_neg] using norm_exp_ofReal_mul_I (-t)

lemma airyOscExp_taylor_bound (n : ℕ) (t : ℝ) :
    ‖airyOscExp t - taylorWithinEval airyOscExp n (uIcc 0 t) 0 t‖ ≤
      |t| ^ (n + 1) / ((Nat.factorial n) : ℝ) := by
  by_cases ht : (0 : ℝ) = t
  · subst t
    simp
  have hu := uniqueDiffOn_uIcc ht
  rw [taylor_integral_remainder (show ContDiffOn ℝ (n + 1 : ℕ) airyOscExp (uIcc 0 t) from
    (airyOscExp_contDiff _).contDiffOn)]
  have hb : ∀ u ∈ Ι (0 : ℝ) t,
      ‖((t - u) ^ n / ((Nat.factorial n) : ℝ)) •
        iteratedDerivWithin (n + 1) airyOscExp (uIcc 0 t) u‖ ≤
        |t| ^ n / ((Nat.factorial n) : ℝ) := by
    intro u huu
    have hm : u ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc huu
    have hd : |t - u| ≤ |t| := by
      rcases le_total (0 : ℝ) t with h | h
      · rw [uIcc_of_le h] at hm
        rw [abs_of_nonneg h]
        exact abs_sub_le_iff.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · rw [uIcc_comm, uIcc_of_le h] at hm
        rw [abs_of_nonpos h]
        exact abs_sub_le_iff.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (show ContDiffAt ℝ (n + 1 : ℕ)
      airyOscExp u from (airyOscExp_contDiff _).contDiffAt) hm, norm_smul,
      airyOscExp_iteratedDeriv_norm, mul_one, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((Nat.factorial n)))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd n) (Nat.cast_nonneg _)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  apply hh.trans_eq
  simp only [sub_zero]
  rw [pow_succ]
  ring

lemma airyOscExp_taylor_eval (n : ℕ) (t : ℝ) :
    taylorWithinEval airyOscExp n (uIcc 0 t) 0 t = airyOscPoly n t := by
  by_cases ht : (0 : ℝ) = t
  · subst t
    simp [airyOscPoly, airyOscExp, Finset.sum_range_succ']
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
    (show ContDiffAt ℝ k airyOscExp 0 from (airyOscExp_contDiff _).contDiffAt) (left_mem_uIcc),
    airyOscExp_iteratedDeriv]
  simp only [airyOscExp, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one, sub_zero,
    RCLike.real_smul_eq_coe_mul]
  change (((((Nat.factorial k : ℝ)⁻¹ * t ^ k) : ℝ) : ℂ)) * (-I) ^ k =
    (-I) ^ k * (t : ℂ) ^ k / (Nat.factorial k : ℂ)
  push_cast
  ring

lemma airyOscExp_polynomial_bound (n : ℕ) (t : ℝ) :
    ‖airyOscExp t - airyOscPoly n t‖ ≤ |t| ^ (n + 1) / ((Nat.factorial n) : ℝ) := by
  rw [← airyOscExp_taylor_eval]
  exact airyOscExp_taylor_bound n t

lemma airyOscPoly_two (t : ℝ) : airyOscPoly 2 t =
    1 - I * t - (t : ℂ) ^ 2 / 2 := by
  norm_num [airyOscPoly, Finset.sum_range_succ, pow_succ]
  ring

lemma airyOscPoly_three (t : ℝ) : airyOscPoly 3 t =
    1 - I * t - (t : ℂ) ^ 2 / 2 + I * (t : ℂ) ^ 3 / 6 := by
  norm_num [airyOscPoly, Finset.sum_range_succ, pow_succ]
  ring

lemma airyGaussianKernel_norm (m : ℕ) (s : ℂ) (v : ℝ) :
    ‖airyGaussianKernel m s v‖ = |v| ^ m * Real.exp (-s.re * v ^ 2) := by
  simp only [airyGaussianKernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_exp, ← Complex.ofReal_pow, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

lemma airyOscExp_norm (t : ℝ) : ‖airyOscExp t‖ = 1 := by
  simpa using airyOscExp_iteratedDeriv_norm 0 t

def airyCubicKernel (m : ℕ) (b : ℂ) (ε v : ℝ) : ℂ :=
  airyGaussianKernel m b v * airyOscExp (ε * v ^ 3 / 3)

def airyCubicMoment (m : ℕ) (b : ℂ) (ε : ℝ) : ℂ :=
  ∫ v : ℝ, airyCubicKernel m b ε v

def airyCubicApproxZero (b : ℂ) (ε v : ℝ) : ℂ :=
  airyGaussianKernel 0 b v - I * ε / 3 * airyGaussianKernel 3 b v -
    (ε : ℂ) ^ 2 / 18 * airyGaussianKernel 6 b v +
    I * (ε : ℂ) ^ 3 / 162 * airyGaussianKernel 9 b v

def airyCubicApproxFirst (b : ℂ) (ε v : ℝ) : ℂ :=
  airyGaussianKernel 1 b v - I * ε / 3 * airyGaussianKernel 4 b v -
    (ε : ℂ) ^ 2 / 18 * airyGaussianKernel 7 b v

def airyAbsGaussianMoment (m : ℕ) (c : ℝ) : ℝ :=
  ∫ v : ℝ, |v| ^ m * Real.exp (-c * v ^ 2)

lemma airyAbsGaussian_integrable (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ => |v| ^ m * Real.exp (-c * v ^ 2)) := by
  have hh : Integrable (fun v : ℝ => v ^ m * Real.exp (-c * v ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hc
      (by have := Nat.cast_nonneg (α := ℝ) m; linarith : -1 < (m : ℝ))
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using hh.norm

lemma airyAbsGaussianMoment_nonneg (m : ℕ) (c : ℝ) : 0 ≤ airyAbsGaussianMoment m c := by
  exact integral_nonneg (fun _ => by positivity)

lemma airyCubicKernel_integrable (m : ℕ) {b : ℂ} (hb : 0 < b.re) (ε : ℝ) :
    Integrable (airyCubicKernel m b ε) := by
  apply (airyGaussianKernel_integrable m hb).norm.mono'
    (by unfold airyCubicKernel airyGaussianKernel airyOscExp; fun_prop)
  exact ae_of_all _ (fun v => by
    rw [airyCubicKernel, norm_mul, airyOscExp_norm, mul_one])

lemma airyCubicApproxZero_integrable {b : ℂ} (hb : 0 < b.re) (ε : ℝ) :
    Integrable (airyCubicApproxZero b ε) := by
  exact (((airyGaussianKernel_integrable 0 hb).sub
    ((airyGaussianKernel_integrable 3 hb).const_mul _)).sub
    ((airyGaussianKernel_integrable 6 hb).const_mul _)).add
    ((airyGaussianKernel_integrable 9 hb).const_mul _)

lemma airyCubicApproxFirst_integrable {b : ℂ} (hb : 0 < b.re) (ε : ℝ) :
    Integrable (airyCubicApproxFirst b ε) := by
  exact ((airyGaussianKernel_integrable 1 hb).sub
    ((airyGaussianKernel_integrable 4 hb).const_mul _)).sub
    ((airyGaussianKernel_integrable 7 hb).const_mul _)

lemma airyCubicApproxZero_eq (b : ℂ) (ε v : ℝ) :
    airyCubicApproxZero b ε v = airyGaussianKernel 0 b v * airyOscPoly 3 (ε * v ^ 3 / 3) := by
  rw [airyOscPoly_three]
  simp only [airyCubicApproxZero, airyGaussianKernel, pow_zero, one_mul]
  push_cast
  ring

lemma airyCubicApproxFirst_eq (b : ℂ) (ε v : ℝ) :
    airyCubicApproxFirst b ε v = airyGaussianKernel 1 b v * airyOscPoly 2 (ε * v ^ 3 / 3) := by
  rw [airyOscPoly_two]
  simp only [airyCubicApproxFirst, airyGaussianKernel, pow_one]
  push_cast
  ring

lemma airyCubicApproxZero_integral {b : ℂ} (hb : 0 < b.re) (ε : ℝ) :
    (∫ v : ℝ, airyCubicApproxZero b ε v) =
      airyGaussianMoment 0 b * (1 - 5 * (ε : ℂ) ^ 2 / (48 * b ^ 3)) := by
  have hi m := airyGaussianKernel_integrable m hb
  have h03 := integral_sub (hi 0) ((hi 3).const_mul (I * (ε : ℂ) / 3))
  have h036 := integral_sub ((hi 0).sub ((hi 3).const_mul (I * (ε : ℂ) / 3)))
    ((hi 6).const_mul ((ε : ℂ) ^ 2 / 18))
  have hh := integral_add
    (((hi 0).sub ((hi 3).const_mul (I * (ε : ℂ) / 3))).sub
      ((hi 6).const_mul ((ε : ℂ) ^ 2 / 18)))
    ((hi 9).const_mul (I * (ε : ℂ) ^ 3 / 162))
  simp only [Pi.sub_apply, integral_const_mul] at h03 h036 hh
  rw [h03] at h036
  rw [h036] at hh
  unfold airyCubicApproxZero
  rw [hh]
  change airyGaussianMoment 0 b - I * ε / 3 * airyGaussianMoment 3 b -
    (ε : ℂ) ^ 2 / 18 * airyGaussianMoment 6 b +
    I * (ε : ℂ) ^ 3 / 162 * airyGaussianMoment 9 b = _
  rw [show airyGaussianMoment 3 b = 0 from airyGaussianMoment_odd 1 b,
    show airyGaussianMoment 9 b = 0 from airyGaussianMoment_odd 4 b,
    airyGaussianMoment_six hb]
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  field_simp
  ring

lemma airyCubicApproxFirst_integral {b : ℂ} (hb : 0 < b.re) (ε : ℝ) :
    (∫ v : ℝ, airyCubicApproxFirst b ε v) =
      -I * ε / 3 * airyGaussianMoment 4 b := by
  have hi m := airyGaussianKernel_integrable m hb
  have h14 := integral_sub (hi 1) ((hi 4).const_mul (I * (ε : ℂ) / 3))
  have hh := integral_sub ((hi 1).sub ((hi 4).const_mul (I * (ε : ℂ) / 3)))
    ((hi 7).const_mul ((ε : ℂ) ^ 2 / 18))
  simp only [Pi.sub_apply, integral_const_mul] at h14 hh
  rw [h14] at hh
  unfold airyCubicApproxFirst
  rw [hh]
  change airyGaussianMoment 1 b - I * ε / 3 * airyGaussianMoment 4 b -
    (ε : ℂ) ^ 2 / 18 * airyGaussianMoment 7 b = _
  rw [show airyGaussianMoment 1 b = 0 from airyGaussianMoment_odd 0 b,
    show airyGaussianMoment 7 b = 0 from airyGaussianMoment_odd 3 b]
  ring

lemma airyCubicApproxZero_point_bound (b : ℂ) (ε v : ℝ) {c : ℝ} (hcb : c ≤ b.re) :
    ‖airyCubicKernel 0 b ε v - airyCubicApproxZero b ε v‖ ≤
      |ε| ^ 4 * (|v| ^ 12 * Real.exp (-c * v ^ 2)) := by
  rw [airyCubicKernel, airyCubicApproxZero_eq, ← mul_sub, norm_mul,
    airyGaussianKernel_norm]
  have hh := airyOscExp_polynomial_bound 3 (ε * v ^ 3 / 3)
  have ht : |ε * v ^ 3 / 3| ^ (3 + 1) / (Nat.factorial 3 : ℝ) ≤ |ε| ^ 4 * |v| ^ 12 := by
    rw [abs_div, abs_mul, abs_pow]
    norm_num
    calc
      _ = |ε| ^ 4 * |v| ^ 12 / 486 := by ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  have he : Real.exp (-b.re * v ^ 2) ≤ Real.exp (-c * v ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcb (sq_nonneg v)]
  simp only [pow_zero, one_mul]
  calc
    _ ≤ Real.exp (-c * v ^ 2) * (|ε| ^ 4 * |v| ^ 12) :=
      mul_le_mul he (hh.trans ht) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

lemma airyCubicApproxFirst_point_bound (b : ℂ) (ε v : ℝ) {c : ℝ} (hcb : c ≤ b.re) :
    ‖airyCubicKernel 1 b ε v - airyCubicApproxFirst b ε v‖ ≤
      |ε| ^ 3 * (|v| ^ 10 * Real.exp (-c * v ^ 2)) := by
  rw [airyCubicKernel, airyCubicApproxFirst_eq, ← mul_sub, norm_mul,
    airyGaussianKernel_norm]
  have hh := airyOscExp_polynomial_bound 2 (ε * v ^ 3 / 3)
  have ht : |v| * (|ε * v ^ 3 / 3| ^ (2 + 1) / (Nat.factorial 2 : ℝ)) ≤
      |ε| ^ 3 * |v| ^ 10 := by
    rw [abs_div, abs_mul, abs_pow]
    norm_num
    calc
      _ = |ε| ^ 3 * |v| ^ 10 / 54 := by ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  have he : Real.exp (-b.re * v ^ 2) ≤ Real.exp (-c * v ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcb (sq_nonneg v)]
  simp only [pow_one]
  calc
    _ ≤ (|v| * Real.exp (-c * v ^ 2)) *
        (|ε * v ^ 3 / 3| ^ (2 + 1) / (Nat.factorial 2 : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg v)) hh
        (norm_nonneg _) (by positivity)
    _ = Real.exp (-c * v ^ 2) *
        (|v| * (|ε * v ^ 3 / 3| ^ (2 + 1) / (Nat.factorial 2 : ℝ))) := by ring
    _ ≤ Real.exp (-c * v ^ 2) * (|ε| ^ 3 * |v| ^ 10) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by ring

lemma airyCubicMoment_zero_bound {b : ℂ} {c : ℝ} (hc : 0 < c) (hcb : c ≤ b.re) (ε : ℝ) :
    ‖airyCubicMoment 0 b ε -
      airyGaussianMoment 0 b * (1 - 5 * (ε : ℂ) ^ 2 / (48 * b ^ 3))‖ ≤
        airyAbsGaussianMoment 12 c * |ε| ^ 4 := by
  have hb : 0 < b.re := hc.trans_le hcb
  rw [← airyCubicApproxZero_integral hb ε, airyCubicMoment,
    ← integral_sub (airyCubicKernel_integrable 0 hb ε) (airyCubicApproxZero_integrable hb ε)]
  have hh := norm_integral_le_of_norm_le ((airyAbsGaussian_integrable 12 hc).const_mul (|ε| ^ 4))
    (ae_of_all _ (fun v => airyCubicApproxZero_point_bound b ε v hcb))
  rw [integral_const_mul] at hh
  simpa only [airyAbsGaussianMoment, mul_comm] using hh

lemma airyCubicMoment_first_bound {b : ℂ} {c : ℝ} (hc : 0 < c) (hcb : c ≤ b.re) (ε : ℝ) :
    ‖airyCubicMoment 1 b ε - (-I * ε / 3 * airyGaussianMoment 4 b)‖ ≤
        airyAbsGaussianMoment 10 c * |ε| ^ 3 := by
  have hb : 0 < b.re := hc.trans_le hcb
  rw [← airyCubicApproxFirst_integral hb ε, airyCubicMoment,
    ← integral_sub (airyCubicKernel_integrable 1 hb ε) (airyCubicApproxFirst_integrable hb ε)]
  have hh := norm_integral_le_of_norm_le ((airyAbsGaussian_integrable 10 hc).const_mul (|ε| ^ 3))
    (ae_of_all _ (fun v => airyCubicApproxFirst_point_bound b ε v hcb))
  rw [integral_const_mul] at hh
  simpa only [airyAbsGaussianMoment, mul_comm] using hh

lemma airyCubicPair_bound {b : ℂ} {c : ℝ} (hc : 0 < c) (hcb : c ≤ b.re)
    (hbn : ‖b‖ = 1) (ε : ℝ) :
    ‖b * airyCubicMoment 0 b ε + I * ε * airyCubicMoment 1 b ε -
      b * airyGaussianMoment 0 b * (1 + 7 * (ε : ℂ) ^ 2 / (48 * b ^ 3))‖ ≤
        (airyAbsGaussianMoment 12 c + airyAbsGaussianMoment 10 c) * |ε| ^ 4 := by
  have hb : 0 < b.re := hc.trans_le hcb
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  have he : b * airyCubicMoment 0 b ε + I * ε * airyCubicMoment 1 b ε -
      b * airyGaussianMoment 0 b * (1 + 7 * (ε : ℂ) ^ 2 / (48 * b ^ 3)) =
      b * (airyCubicMoment 0 b ε -
        airyGaussianMoment 0 b * (1 - 5 * (ε : ℂ) ^ 2 / (48 * b ^ 3))) +
      I * ε * (airyCubicMoment 1 b ε - (-I * ε / 3 * airyGaussianMoment 4 b)) := by
    rw [airyGaussianMoment_four hb]
    field_simp
    ring_nf
    norm_num
    ring
  rw [he]
  calc
    _ ≤ ‖b * (airyCubicMoment 0 b ε -
          airyGaussianMoment 0 b * (1 - 5 * (ε : ℂ) ^ 2 / (48 * b ^ 3)))‖ +
        ‖I * ε * (airyCubicMoment 1 b ε -
          (-I * ε / 3 * airyGaussianMoment 4 b))‖ := norm_add_le _ _
    _ = ‖b‖ * ‖airyCubicMoment 0 b ε -
          airyGaussianMoment 0 b * (1 - 5 * (ε : ℂ) ^ 2 / (48 * b ^ 3))‖ +
        ‖I * (ε : ℂ)‖ * ‖airyCubicMoment 1 b ε -
          (-I * ε / 3 * airyGaussianMoment 4 b)‖ := by rw [norm_mul, norm_mul]
    _ ≤ airyAbsGaussianMoment 12 c * |ε| ^ 4 +
        |ε| * (airyAbsGaussianMoment 10 c * |ε| ^ 3) := by
      rw [hbn, one_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact add_le_add (airyCubicMoment_zero_bound hc hcb ε)
        (mul_le_mul_of_nonneg_left (airyCubicMoment_first_bound hc hcb ε) (abs_nonneg ε))
    _ = _ := by ring

lemma airyGaussianMoment_square_root {q : ℂ} (hq : 0 < q.re) (hb : 0 < (q ^ 2).re) :
    airyGaussianMoment 0 (q ^ 2) = (Real.sqrt Real.pi : ℂ) / q := by
  have hq0 : q ≠ 0 := by intro he; simp [he] at hq
  have hn : 0 < Complex.normSq q := Complex.normSq_pos.mpr hq0
  have hx : 0 < ((Real.sqrt Real.pi : ℂ) / q).re := by
    rw [div_re]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (Real.sqrt_pos_of_pos Real.pi_pos) hq) hn
  have he : ((Real.sqrt Real.pi : ℂ) / q) ^ 2 = Real.pi / q ^ 2 := by
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [airyGaussianMoment_zero hb, ← he,
    show (1 / 2 : ℂ) = 2⁻¹ by norm_num, sq_cpow_two_inv hx]

lemma airyVertical_scaled_zero (p : ℝ) (hp : 0 < p) (b : ℂ) (u : ℝ) :
    airyVerticalKernel 0 ((p : ℂ) ^ 2 * b) (u / p) =
      airyCubicKernel 0 b (p⁻¹ ^ 3) u := by
  simp only [airyVerticalKernel, airyCubicKernel, airyGaussianKernel, airyOscExp,
    pow_zero, one_mul]
  rw [← exp_add]
  congr 1
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  field_simp [hp0]
  ring

lemma airyVertical_scaled_one (p : ℝ) (hp : 0 < p) (b : ℂ) (u : ℝ) :
    airyVerticalKernel 1 ((p : ℂ) ^ 2 * b) (u / p) =
      -(p : ℂ) ^ 2 * (b * airyCubicKernel 0 b (p⁻¹ ^ 3) u +
        I * (p⁻¹ ^ 3 : ℝ) * airyCubicKernel 1 b (p⁻¹ ^ 3) u) := by
  have he : exp (-((p : ℂ) ^ 2 * b) * ((u / p : ℝ) : ℂ) ^ 2 -
      ((u / p : ℝ) : ℂ) ^ 3 / 3 * I) =
      exp (-b * (u : ℂ) ^ 2) * airyOscExp (p⁻¹ ^ 3 * u ^ 3 / 3) := by
    simpa only [airyVerticalKernel, airyCubicKernel, airyGaussianKernel, pow_zero, one_mul]
      using airyVertical_scaled_zero p hp b u
  simp only [airyVerticalKernel, pow_one, he, airyCubicKernel, airyGaussianKernel,
    pow_zero, one_mul, pow_one]
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  field_simp [hp0]

lemma actualAi_scaled (p : ℝ) (hp : 0 < p) {b : ℂ} (hb : 0 < b.re) :
    actualAi (((p : ℂ) ^ 2 * b) ^ 2) =
      exp (-(2 / 3 : ℂ) * ((p : ℂ) ^ 2 * b) ^ 3) / (2 * Real.pi * p) *
        airyCubicMoment 0 b (p⁻¹ ^ 3) := by
  have hs : 0 < (((p : ℂ) ^ 2 * b)).re := by
    simpa only [← Complex.ofReal_pow, re_ofReal_mul] using mul_pos (pow_pos hp 2) hb
  have hh := Measure.integral_comp_div (airyVerticalKernel 0 ((p : ℂ) ^ 2 * b)) p
  simp only [airyVertical_scaled_zero p hp, abs_of_pos hp, RCLike.real_smul_eq_coe_mul] at hh
  change airyCubicMoment 0 b (p⁻¹ ^ 3) =
    (p : ℂ) * (∫ v : ℝ, airyVerticalKernel 0 ((p : ℂ) ^ 2 * b) v) at hh
  rw [actualAi_vertical_sqr _ hs]
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : (∫ v : ℝ, airyVerticalKernel 0 ((p : ℂ) ^ 2 * b) v) =
      airyCubicMoment 0 b (p⁻¹ ^ 3) / (p : ℂ) := by
    apply (eq_div_iff hp0).mpr
    linear_combination -hh
  rw [he]
  field_simp [hp0]

lemma actualAiPrime_scaled (p : ℝ) (hp : 0 < p) {b : ℂ} (hb : 0 < b.re) :
    actualAiPrime (((p : ℂ) ^ 2 * b) ^ 2) =
      -exp (-(2 / 3 : ℂ) * ((p : ℂ) ^ 2 * b) ^ 3) * p / (2 * Real.pi) *
        (b * airyCubicMoment 0 b (p⁻¹ ^ 3) +
          I * (p⁻¹ ^ 3 : ℝ) * airyCubicMoment 1 b (p⁻¹ ^ 3)) := by
  have hs : 0 < (((p : ℂ) ^ 2 * b)).re := by
    simpa only [← Complex.ofReal_pow, re_ofReal_mul] using mul_pos (pow_pos hp 2) hb
  have hh := Measure.integral_comp_div (airyVerticalKernel 1 ((p : ℂ) ^ 2 * b)) p
  simp only [airyVertical_scaled_one p hp, abs_of_pos hp, RCLike.real_smul_eq_coe_mul] at hh
  rw [integral_const_mul] at hh
  have hj := integral_add ((airyCubicKernel_integrable 0 hb (p⁻¹ ^ 3)).const_mul b)
    ((airyCubicKernel_integrable 1 hb (p⁻¹ ^ 3)).const_mul (I * (p⁻¹ ^ 3 : ℝ)))
  simp only [integral_const_mul] at hj
  rw [hj] at hh
  change -(p : ℂ) ^ 2 * (b * airyCubicMoment 0 b (p⁻¹ ^ 3) +
    I * (p⁻¹ ^ 3 : ℝ) * airyCubicMoment 1 b (p⁻¹ ^ 3)) =
    (p : ℂ) * (∫ v : ℝ, airyVerticalKernel 1 ((p : ℂ) ^ 2 * b) v) at hh
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : (∫ v : ℝ, airyVerticalKernel 1 ((p : ℂ) ^ 2 * b) v) =
      -(p : ℂ) * (b * airyCubicMoment 0 b (p⁻¹ ^ 3) +
        I * (p⁻¹ ^ 3 : ℝ) * airyCubicMoment 1 b (p⁻¹ ^ 3)) := by
    apply (mul_left_cancel₀ hp0)
    linear_combination -hh
  rw [actualAiPrime_vertical_sqr _ hs, he]
  ring

def airyQuarterScale (z : ℂ) : ℝ := ‖z‖ ^ (1 / 4 : ℝ)
def airyQuarterPhase (z : ℂ) : ℂ := exp ((arg z / 4 : ℝ) * I)
def airySaddlePhase (z : ℂ) : ℂ := (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)
def airyNormalizedAi (z : ℂ) : ℂ :=
  2 * (Real.sqrt Real.pi : ℂ) * z ^ (1 / 4 : ℂ) * exp (airySaddlePhase z) * actualAi z
def airyNormalizedAiPrime (z : ℂ) : ℂ :=
  -2 * (Real.sqrt Real.pi : ℂ) * z ^ (-1 / 4 : ℂ) * exp (airySaddlePhase z) * actualAiPrime z

lemma airyQuarterScale_pos {z : ℂ} (hz : z ≠ 0) : 0 < airyQuarterScale z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

lemma airyQuarterPhase_norm (z : ℂ) : ‖airyQuarterPhase z‖ = 1 := by
  exact norm_exp_ofReal_mul_I _

lemma airyQuarter_polar (z : ℂ) :
    z ^ (1 / 4 : ℂ) = (airyQuarterScale z : ℂ) * airyQuarterPhase z := by
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, cpow_ofReal]
  unfold airyQuarterScale airyQuarterPhase
  rw [exp_mul_I]
  norm_cast
  congr 2 <;> ring

lemma airyQuarterScale_four (z : ℂ) : airyQuarterScale z ^ 4 = ‖z‖ := by
  rw [airyQuarterScale, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
  norm_num

lemma airyQuarterPhase_four (z : ℂ) :
    airyQuarterPhase z ^ 4 = exp ((arg z : ℂ) * I) := by
  rw [airyQuarterPhase, ← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma airyQuarter_saddle_square (z : ℂ) :
    ((airyQuarterScale z : ℂ) ^ 2 * airyQuarterPhase z ^ 2) ^ 2 = z := by
  rw [mul_pow, ← pow_mul, ← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [← Complex.ofReal_pow, airyQuarterScale_four, airyQuarterPhase_four]
  exact norm_mul_exp_arg_mul_I z

lemma airyQuarter_saddle_cube (z : ℂ) :
    ((airyQuarterScale z : ℂ) ^ 2 * airyQuarterPhase z ^ 2) ^ 3 = z ^ (3 / 2 : ℂ) := by
  rw [← mul_pow, ← airyQuarter_polar, ← pow_mul, ← cpow_mul_nat]
  norm_num

lemma airyQuarterPhase_re_pos {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (harg : |arg z| ≤ Real.pi - δ) :
    0 < (airyQuarterPhase z).re := by
  rw [airyQuarterPhase, exp_re]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
    Real.exp_zero, one_mul, mul_im, mul_one, add_zero]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [le_abs_self (arg z), neg_le_abs (arg z), Real.pi_pos]

lemma airyHalfPhase_re_lower {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (harg : |arg z| ≤ Real.pi - δ) :
    Real.sin (δ / 2) ≤ (airyQuarterPhase z ^ 2).re := by
  rw [airyQuarterPhase, ← exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have he : (2 : ℂ) * ((arg z / 4 : ℝ) * I) = ((arg z / 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [he, exp_re]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
    Real.exp_zero, one_mul, mul_im, mul_one, add_zero]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (abs_nonneg (arg z))
    (by norm_num : (0 : ℝ) ≤ 2)) (by linarith : (Real.pi - δ) / 2 ≤ Real.pi)
      (by linarith : |arg z| / 2 ≤ (Real.pi - δ) / 2)
  rw [show |arg z| / 2 = |arg z / 2| by rw [abs_div]; norm_num, Real.cos_abs] at hh
  have he : (Real.pi - δ) / 2 = Real.pi / 2 - δ / 2 := by ring
  simpa only [he, Real.cos_pi_div_two_sub] using hh

lemma airyHalfPhase_positive {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (harg : |arg z| ≤ Real.pi - δ) : 0 < (airyQuarterPhase z ^ 2).re := by
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < δ / 2)
    (by linarith : δ / 2 < Real.pi)).trans_le (airyHalfPhase_re_lower hδ hδπ harg)

lemma airyQuarter_epsilon_four {z : ℂ} (hz : z ≠ 0) :
    |(airyQuarterScale z)⁻¹ ^ 3| ^ 4 = ‖z‖ ^ (-3 : ℝ) := by
  have hp := airyQuarterScale_pos hz
  rw [abs_pow, abs_of_pos (inv_pos.mpr hp), ← pow_mul]
  have he : airyQuarterScale z ^ 12 = ‖z‖ ^ 3 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, airyQuarterScale_four]
  rw [inv_pow, he, Real.rpow_neg (norm_nonneg z), Real.rpow_ofNat]

lemma airyQuarter_negative_three_halves {z : ℂ} (hz : z ≠ 0) :
    (((airyQuarterScale z)⁻¹ ^ 3 : ℝ) : ℂ) ^ 2 / (airyQuarterPhase z ^ 2) ^ 3 =
      z ^ (-3 / 2 : ℂ) := by
  have hp0 : (airyQuarterScale z : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (airyQuarterScale_pos hz).ne'
  have hq0 : airyQuarterPhase z ≠ 0 := exp_ne_zero _
  rw [show (-3 / 2 : ℂ) = -(3 / 2 : ℂ) by norm_num, cpow_neg,
    ← airyQuarter_saddle_cube]
  push_cast
  field_simp [hp0, hq0]

lemma airyNormalizedAi_cubic {z : ℂ} (hz : z ≠ 0)
    (hb : 0 < (airyQuarterPhase z ^ 2).re) :
    airyNormalizedAi z = airyQuarterPhase z / (Real.sqrt Real.pi : ℂ) *
      airyCubicMoment 0 (airyQuarterPhase z ^ 2) ((airyQuarterScale z)⁻¹ ^ 3) := by
  have hp := airyQuarterScale_pos hz
  have hp0 : (airyQuarterScale z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hh := actualAi_scaled (airyQuarterScale z) hp hb
  rw [airyQuarter_saddle_square, airyQuarter_saddle_cube] at hh
  have he : -(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) = -airySaddlePhase z := by
    unfold airySaddlePhase
    ring
  rw [he, exp_neg] at hh
  rw [airyNormalizedAi, hh, airyQuarter_polar]
  have hn : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos Real.pi_pos).ne'
  field_simp [hp0, hn, exp_ne_zero]
  ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

lemma airyNormalizedAiPrime_cubic {z : ℂ} (hz : z ≠ 0)
    (hb : 0 < (airyQuarterPhase z ^ 2).re) :
    airyNormalizedAiPrime z = 1 / ((Real.sqrt Real.pi : ℂ) * airyQuarterPhase z) *
      (airyQuarterPhase z ^ 2 *
        airyCubicMoment 0 (airyQuarterPhase z ^ 2) ((airyQuarterScale z)⁻¹ ^ 3) +
      I * ((airyQuarterScale z)⁻¹ ^ 3 : ℝ) *
        airyCubicMoment 1 (airyQuarterPhase z ^ 2) ((airyQuarterScale z)⁻¹ ^ 3)) := by
  have hp := airyQuarterScale_pos hz
  have hp0 : (airyQuarterScale z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hq0 : airyQuarterPhase z ≠ 0 := exp_ne_zero _
  have hh := actualAiPrime_scaled (airyQuarterScale z) hp hb
  rw [airyQuarter_saddle_square, airyQuarter_saddle_cube] at hh
  have he : -(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) = -airySaddlePhase z := by
    unfold airySaddlePhase
    ring
  rw [he, exp_neg] at hh
  rw [airyNormalizedAiPrime, hh,
    show (-1 / 4 : ℂ) = -(1 / 4 : ℂ) by norm_num, cpow_neg, airyQuarter_polar]
  have hn : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos Real.pi_pos).ne'
  field_simp [hp0, hq0, hn, exp_ne_zero]
  ring_nf
  norm_num [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

lemma airyNormalizedAi_first_bound {z : ℂ} (hz : z ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (harg : |arg z| ≤ Real.pi - δ) :
    ‖airyNormalizedAi z - (1 - (5 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤
      airyAbsGaussianMoment 12 (Real.sin (δ / 2)) / Real.sqrt Real.pi * ‖z‖ ^ (-3 : ℝ) := by
  let c := Real.sin (δ / 2)
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb := airyHalfPhase_positive hδ hδπ harg
  have hq := airyQuarterPhase_re_pos hδ harg
  have hcb := airyHalfPhase_re_lower hδ hδπ harg
  have hq0 : airyQuarterPhase z ≠ 0 := exp_ne_zero _
  have hn0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos Real.pi_pos).ne'
  have hg := airyGaussianMoment_square_root hq hb
  have he : (1 - (5 / 48 : ℂ) * z ^ (-3 / 2 : ℂ)) =
      airyQuarterPhase z / (Real.sqrt Real.pi : ℂ) *
        (airyGaussianMoment 0 (airyQuarterPhase z ^ 2) *
        (1 - 5 * (((airyQuarterScale z)⁻¹ ^ 3 : ℝ) : ℂ) ^ 2 /
          (48 * (airyQuarterPhase z ^ 2) ^ 3))) := by
    rw [hg, ← airyQuarter_negative_three_halves hz]
    field_simp [hq0, hn0]
  rw [airyNormalizedAi_cubic hz hb, he, ← mul_sub, norm_mul]
  have hn : ‖airyQuarterPhase z / (Real.sqrt Real.pi : ℂ)‖ = 1 / Real.sqrt Real.pi := by
    rw [norm_div, airyQuarterPhase_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos_of_pos Real.pi_pos)]
  rw [hn]
  calc
    _ ≤ (1 / Real.sqrt Real.pi) *
        (airyAbsGaussianMoment 12 c * |(airyQuarterScale z)⁻¹ ^ 3| ^ 4) :=
      mul_le_mul_of_nonneg_left (airyCubicMoment_zero_bound hc hcb _)
        (by positivity)
    _ = _ := by rw [airyQuarter_epsilon_four hz]; ring

lemma airyNormalizedAiPrime_first_bound {z : ℂ} (hz : z ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (harg : |arg z| ≤ Real.pi - δ) :
    ‖airyNormalizedAiPrime z - (1 + (7 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤
      (airyAbsGaussianMoment 12 (Real.sin (δ / 2)) +
        airyAbsGaussianMoment 10 (Real.sin (δ / 2))) / Real.sqrt Real.pi * ‖z‖ ^ (-3 : ℝ) := by
  let c := Real.sin (δ / 2)
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb := airyHalfPhase_positive hδ hδπ harg
  have hq := airyQuarterPhase_re_pos hδ harg
  have hcb := airyHalfPhase_re_lower hδ hδπ harg
  have hq0 : airyQuarterPhase z ≠ 0 := exp_ne_zero _
  have hn0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos Real.pi_pos).ne'
  have hg := airyGaussianMoment_square_root hq hb
  have he : (1 + (7 / 48 : ℂ) * z ^ (-3 / 2 : ℂ)) =
      (1 / ((Real.sqrt Real.pi : ℂ) * airyQuarterPhase z)) *
        ((airyQuarterPhase z ^ 2) * airyGaussianMoment 0 (airyQuarterPhase z ^ 2) *
        (1 + 7 * (((airyQuarterScale z)⁻¹ ^ 3 : ℝ) : ℂ) ^ 2 /
          (48 * (airyQuarterPhase z ^ 2) ^ 3))) := by
    rw [hg, ← airyQuarter_negative_three_halves hz]
    field_simp [hq0, hn0]
  rw [airyNormalizedAiPrime_cubic hz hb, he, ← mul_sub, norm_mul]
  have hn : ‖1 / ((Real.sqrt Real.pi : ℂ) * airyQuarterPhase z)‖ =
      1 / Real.sqrt Real.pi := by
    rw [norm_div, norm_one, norm_mul, airyQuarterPhase_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos_of_pos Real.pi_pos)]
  rw [hn]
  have hbn : ‖airyQuarterPhase z ^ 2‖ = 1 := by rw [norm_pow, airyQuarterPhase_norm, one_pow]
  calc
    _ ≤ (1 / Real.sqrt Real.pi) *
        ((airyAbsGaussianMoment 12 c + airyAbsGaussianMoment 10 c) *
          |(airyQuarterScale z)⁻¹ ^ 3| ^ 4) :=
      mul_le_mul_of_nonneg_left (airyCubicPair_bound hc hcb hbn _) (by positivity)
    _ = _ := by rw [airyQuarter_epsilon_four hz]; ring

def airySectorErrorConstant (δ : ℝ) : ℝ :=
  (airyAbsGaussianMoment 12 (Real.sin (δ / 2)) +
    airyAbsGaussianMoment 10 (Real.sin (δ / 2))) / Real.sqrt Real.pi + 1

lemma airySectorErrorConstant_pos (δ : ℝ) : 0 < airySectorErrorConstant δ := by
  have h0 := airyAbsGaussianMoment_nonneg 12 (Real.sin (δ / 2))
  have h1 := airyAbsGaussianMoment_nonneg 10 (Real.sin (δ / 2))
  have hp := Real.sqrt_pos_of_pos Real.pi_pos
  unfold airySectorErrorConstant
  positivity

/-- Original (2.27), N=1, uniformly on each genuine closed principal subsector.
The SAME Ai/Ai′ are used, with a constant depending only on δ. -/
theorem actualAi_uniform_first_correction {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (harg : |arg z| ≤ Real.pi - δ) :
    ‖airyNormalizedAi z - (1 - (5 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤
      airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) ∧
    ‖airyNormalizedAiPrime z - (1 + (7 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤
      airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have h0 := airyNormalizedAi_first_bound hz0 hδ hδπ harg
  have h1 := airyNormalizedAiPrime_first_bound hz0 hδ hδπ harg
  have hA := airyAbsGaussianMoment_nonneg 10 (Real.sin (δ / 2))
  have hp := Real.sqrt_pos_of_pos Real.pi_pos
  constructor
  · apply h0.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg z) _)
    unfold airySectorErrorConstant
    rw [add_div]
    have hh := div_nonneg hA hp.le
    linarith
  · apply h1.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg z) _)
    unfold airySectorErrorConstant
    linarith

end WP.Analysis.ActualAiry
