import Papers.WP.Proof.Analysis.Painleve.CCH.ActualHatPeriodPF
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallCircleValues
import Papers.WP.Proof.Analysis.Painleve.CCH.Note9BranchOrientation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual annular sheet for the hat contour and the original small circle.
No equality of periods is an input to this construction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveActualHat
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeSmallCircle PainleveNote9FullDomain PainleveOriginalContour PainleveCardano
open PainleveNativeContourVariation
open scoped Topology

def hatSmallDomain : Set ℂ := {s | 0 < s.im ∧ ‖s‖ < 1 / 10000}
def hatAnnulus : Set ℂ := {u | 1 ≤ ‖u‖ ∧ (-1 ≤ u.re ∨ 0 ≤ u.im)}
def hatAnnularRoot (s u : ℂ) : ℂ :=
  u / ((Real.sqrt 3 : ℝ) : ℂ) * sqrt (u - nativeRoot1 s) *
    sqrt (1 - nativeRoot2 s / u) * sqrt (1 - nativeRoot3 s / u)

lemma hatSmall_subset_full : hatSmallDomain ⊆ note9FullDomain := by
  intro s hs
  exact ⟨hs.1, by linarith [hs.2]⟩
lemma hatSmall_subset_circle : hatSmallDomain ⊆ smallCircleDomain := by
  intro s hs
  exact (show ‖s‖ < 1 / 6 by linarith [hs.2])

lemma root_norm_identity {s u : ℂ} (hu : nativeCubic u s = 0) :
    ‖u‖ ^ 2 * ‖u + 3‖ = 3 * ‖s‖ := by
  have he : u ^ 2 * (u + 3) = -3 * s := by
    unfold nativeCubic at hu
    linear_combination 3 * hu
  have hn := congrArg norm he
  simpa only [norm_mul, norm_pow, norm_neg, norm_ofNat] using hn

lemma hatSmall_roots {s : ℂ} (hs : s ∈ hatSmallDomain) :
    ‖nativeRoot2 s‖ < 1 / 10 ∧ ‖nativeRoot3 s‖ < 1 / 10 ∧
      ‖nativeRoot1 s + 3‖ < 1 / 1000 := by
  have hl := nativeRoots_locations hs.1
  have h1 := root_norm_identity (cardanoRoot_equation 2 hs.1)
  have h2 := root_norm_identity (cardanoRoot_equation 1 hs.1)
  have h3 := root_norm_identity (cardanoRoot_equation 0 hs.1)
  change ‖nativeRoot1 s‖ ^ 2 * ‖nativeRoot1 s + 3‖ = 3 * ‖s‖ at h1
  change ‖nativeRoot2 s‖ ^ 2 * ‖nativeRoot2 s + 3‖ = 3 * ‖s‖ at h2
  change ‖nativeRoot3 s‖ ^ 2 * ‖nativeRoot3 s + 3‖ = 3 * ‖s‖ at h3
  have hr1 := (abs_le.mp (abs_re_le_norm (nativeRoot1 s))).1
  have hn1 : 2 < ‖nativeRoot1 s‖ := by linarith [hl.2.1]
  have hd1 : ‖nativeRoot1 s + 3‖ < 1 / 1000 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ ‖nativeRoot1 s‖ ^ 2 by nlinarith)
      (norm_nonneg (nativeRoot1 s + 3))
    nlinarith [hs.2]
  have hn3 : ‖nativeRoot3 s‖ < 1 / 10 := by
    have hh := (abs_le.mp (abs_re_le_norm (nativeRoot3 s + 3))).2
    norm_num at hh
    have ht := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ ‖nativeRoot3 s + 3‖ by
      linarith [hl.2.2.2.2]) (sq_nonneg ‖nativeRoot3 s‖)
    nlinarith [norm_nonneg (nativeRoot3 s), hs.2]
  refine ⟨?_, hn3, hd1⟩
  by_contra! hn2
  have hb : ‖nativeRoot2 s + 3‖ < 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (1 / 100 : ℝ) ≤ ‖nativeRoot2 s‖ ^ 2 by nlinarith)
      (norm_nonneg (nativeRoot2 s + 3))
    nlinarith [hs.2]
  have hr := abs_le.mp (abs_re_le_norm (nativeRoot2 s + 3))
  have hi := abs_le.mp (abs_im_le_norm (nativeRoot2 s + 3))
  norm_num at hr hi
  have hx : (nativeRoot2 s).re < -11 / 4 := by linarith [hr.2]
  have hy : (nativeRoot2 s).im < 1 / 4 := by linarith [hi.2]
  have hsq : (nativeRoot2 s).im ^ 2 < 1 / 16 := by nlinarith [hl.2.2.1]
  have hprod : 0 < (nativeRoot2 s).re * ((nativeRoot2 s).re + 2) -
      (nativeRoot2 s).im ^ 2 / 3 := by nlinarith
  have he := congrArg Complex.im (cardanoRoot_equation 1 hs.1)
  change (nativeCubic (nativeRoot2 s) s).im = 0 at he
  rw [nativeCubic_im_components] at he
  nlinarith [mul_pos hl.2.2.1 hprod, hs.1]

lemma nativeCubic_factor (s u : ℂ) (hs : 0 < s.im) :
    nativeCubic u s = (u - nativeRoot1 s) * (u - nativeRoot2 s) *
      (u - nativeRoot3 s) / 3 := by
  have hh := congrArg (fun p : Polynomial ℂ => p.eval u) (nativeRootPolynomial_factor hs)
  rw [nativeRootPolynomial_eval, Polynomial.eval_prod] at hh
  norm_num [Fin.prod_univ_succ, nativeRoot1, nativeRoot2, nativeRoot3] at hh
  unfold nativeRoot1 nativeRoot2 nativeRoot3
  linear_combination hh / 3

lemma hatAnnulus_ne_zero {u : ℂ} (hu : u ∈ hatAnnulus) : u ≠ 0 := by
  intro he
  have hn := hu.1
  rw [he, norm_zero] at hn
  linarith

lemma hatAnnular_factors_slit {s u : ℂ} (hs : s ∈ hatSmallDomain)
    (hu : u ∈ hatAnnulus) :
    u - nativeRoot1 s ∈ slitPlane ∧ 1 - nativeRoot2 s / u ∈ slitPlane ∧
      1 - nativeRoot3 s / u ∈ slitPlane := by
  have hl := nativeRoots_locations hs.1
  have hr := hatSmall_roots hs
  have hj (r : ℂ) (hn : ‖r‖ < 1 / 10) : 1 - r / u ∈ slitPlane := by
    apply Or.inl
    have hq : ‖r / u‖ < 1 := by
      rw [norm_div]
      apply (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hu.1)).mpr
      linarith [hu.1]
    have hh := (abs_le.mp (abs_re_le_norm (r / u))).2
    simp only [sub_re, one_re]
    linarith
  refine ⟨?_, hj _ hr.1, hj _ hr.2.1⟩
  rcases hu.2 with hx | hy
  · apply Or.inl
    simp only [sub_re]
    linarith [hl.2.1]
  · apply Or.inr
    simp only [sub_im]
    exact (show 0 < u.im - (nativeRoot1 s).im by linarith [hl.1]).ne'

lemma hatAnnularRoot_square {s u : ℂ} (hs : s ∈ hatSmallDomain)
    (hu : u ∈ hatAnnulus) : hatAnnularRoot s u ^ 2 = nativeCubic u s := by
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hatAnnularRoot, mul_pow, mul_pow, mul_pow, div_pow, hscale,
    lowerSqrt_square, lowerSqrt_square, lowerSqrt_square, nativeCubic_factor s u hs.1]
  field_simp [hatAnnulus_ne_zero hu]

lemma hatAnnularRoot_analytic {s u : ℂ} (hs : s ∈ hatSmallDomain)
    (hu : u ∈ hatAnnulus) : AnalyticAt ℂ (hatAnnularRoot s) u := by
  have hz := hatAnnulus_ne_zero hu
  have hcut := hatAnnular_factors_slit hs hu
  have h1 : AnalyticAt ℂ (fun v => sqrt (v - nativeRoot1 s)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hcut.1).comp
      (f := fun v => v - nativeRoot1 s) (analyticAt_id.sub analyticAt_const)
  have h2 (r : ℂ) (hc : 1 - r / u ∈ slitPlane) :
      AnalyticAt ℂ (fun v => sqrt (1 - r / v)) u :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hc).comp
      (f := fun v => 1 - r / v) (analyticAt_const.sub (analyticAt_const.div analyticAt_id hz))
  exact (((analyticAt_id.div_const).mul h1).mul
    (h2 _ hcut.2.1)).mul (h2 _ hcut.2.2)

lemma sqrt_distance_one (z : ℂ) : ‖sqrt z - 1‖ ≤ ‖z - 1‖ := by
  have he : (sqrt z - 1) * (sqrt z + 1) = z - 1 := by
    linear_combination lowerSqrt_square z
  have hnorm : 1 ≤ ‖sqrt z + 1‖ := by
    have hh := (abs_le.mp (abs_re_le_norm (sqrt z + 1))).2
    simp only [add_re, one_re] at hh
    linarith [lowerSqrt_re_nonneg z]
  have hh := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (sqrt z - 1))
  rw [← norm_mul, he] at hh
  simpa using hh

lemma hatAnnularRoot_base {s : ℂ} (hs : s ∈ hatSmallDomain) :
    hatAnnularRoot s (-1) = hatRoot 0 s 0 := by
  have hu : (-1 : ℂ) ∈ hatAnnulus := by norm_num [hatAnnulus]
  have hr := hatSmall_roots hs
  let a : ℂ := sqrt (-1 - nativeRoot1 s) / ((Real.sqrt 3 : ℝ) : ℂ)
  let b : ℂ := sqrt (1 + nativeRoot2 s)
  let c : ℂ := sqrt (1 + nativeRoot3 s)
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have ha2 : a ^ 2 = (-1 - nativeRoot1 s) / 3 := by
    dsimp [a]
    rw [div_pow, lowerSqrt_square, hscale]
  have han : ‖a‖ < 1 := by
    have ht : ‖-1 - nativeRoot1 s‖ < 3 := by
      have he : -1 - nativeRoot1 s = 2 - (nativeRoot1 s + 3) := by ring
      rw [he]
      have hh := norm_sub_le (2 : ℂ) (nativeRoot1 s + 3)
      norm_num at hh
      linarith [hr.2.2]
    have hh := congrArg norm ha2
    rw [norm_pow] at hh
    conv_rhs at hh => rw [norm_div]; norm_num
    nlinarith [norm_nonneg a]
  have har : 1 / 2 < a.re := by
    have hn : 0 ≤ a.re := by
      dsimp [a]
      simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, Complex.normSq_ofReal, zero_div, add_zero]
      exact div_nonneg (mul_nonneg (lowerSqrt_re_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hh := congrArg Complex.re ha2
    have ht := (abs_le.mp (abs_re_le_norm (nativeRoot1 s + 3))).2
    norm_num at ht
    norm_num [pow_two, Complex.mul_re, Complex.div_re] at hh
    nlinarith [sq_nonneg a.im, hr.2.2]
  have hb : ‖b - 1‖ < 1 / 10 := by
    have hh := sqrt_distance_one (1 + nativeRoot2 s)
    have he : ‖1 + nativeRoot2 s - 1‖ < 1 / 10 := by simpa using hr.1
    exact hh.trans_lt he
  have hc : ‖c - 1‖ < 1 / 10 := by
    have hh := sqrt_distance_one (1 + nativeRoot3 s)
    have he : ‖1 + nativeRoot3 s - 1‖ < 1 / 10 := by simpa using hr.2.1
    exact hh.trans_lt he
  have hbc : ‖b * c - 1‖ < 21 / 100 := by
    have he : b * c - 1 = (b - 1) * (c - 1) + (b - 1) + (c - 1) := by ring
    rw [he]
    have hh := (norm_add_le ((b - 1) * (c - 1)) (b - 1)).trans
      (le_refl (‖(b - 1) * (c - 1)‖ + ‖b - 1‖))
    have ht := norm_add_le ((b - 1) * (c - 1) + (b - 1)) (c - 1)
    rw [norm_mul] at hh
    nlinarith [norm_nonneg (b - 1), norm_nonneg (c - 1)]
  have habc : 0 < (a * b * c).re := by
    have he : a * b * c - a = a * (b * c - 1) := by ring
    have hn : ‖a * b * c - a‖ < 21 / 100 := by
      rw [he, norm_mul]
      nlinarith [norm_nonneg a, norm_nonneg (b * c - 1)]
    have hh := (abs_le.mp (abs_re_le_norm (a * b * c - a))).1
    simp only [sub_re] at hh
    linarith
  have he : hatAnnularRoot s (-1) = -(a * b * c) := by
    dsimp [hatAnnularRoot, a, b, c]
    simp only [div_neg, div_one, sub_neg_eq_add]
    ring
  have hroot := hatAnnularRoot_square hs hu
  have hbase := hatRoot_square 0 s 0
  have hnegative : (hatRoot 0 s 0).re < 0 := by
    rw [hatRoot_base_calibration, neg_re]
    apply neg_neg_of_pos
    apply lowerSqrt_re_pos_of_re_pos
    have hh := (abs_le.mp (abs_re_le_norm s)).1
    norm_num
    linarith [hs.2]
  have hsquare : (-hatAnnularRoot s (-1)) ^ 2 = (-hatRoot 0 s 0) ^ 2 := by
    rw [neg_sq, neg_sq, hroot, hbase, (hatCoordinate_endpoints _).1]
    rfl
  have hh := eq_of_square_of_re_pos hsquare
    (by rw [he]; simpa using habc) (by simpa using neg_pos.mpr hnegative)
  exact neg_injective hh

lemma hatCoordinate_annulus (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatCoordinate i t ∈ hatAnnulus := by
  have hr := abs_le.mp (abs_re_le_norm (hatCoordinate i t))
  have hi := abs_le.mp (abs_im_le_norm (hatCoordinate i t))
  constructor
  · fin_cases i <;> norm_num [hatCoordinate, hatVertex, mul_re, mul_im] at hr hi ⊢ <;>
      linarith [ht.1, ht.2]
  · fin_cases i
    · left; norm_num [hatCoordinate, hatVertex]
    · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.1]
    · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.1]
    · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    · left; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.2]
    · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]
    · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]; linarith [ht.2]
    · right; norm_num [hatCoordinate, hatVertex, mul_re, mul_im]

lemma hatAnnularRoot_ne_zero {s u : ℂ} (hs : s ∈ hatSmallDomain)
    (hu : u ∈ hatAnnulus) : hatAnnularRoot s u ≠ 0 := by
  have hcut := hatAnnular_factors_slit hs hu
  have hroot (z : ℂ) (hz : z ∈ slitPlane) : sqrt z ≠ 0 := by
    intro he
    have hh := lowerSqrt_square z
    rw [he, zero_pow (by norm_num)] at hh
    exact (Complex.slitPlane_ne_zero hz) hh.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (hatAnnulus_ne_zero hu) native_vertical_scale_ne_zero)
    (hroot _ hcut.1)) (hroot _ hcut.2.1)) (hroot _ hcut.2.2)

lemma hatAnnularRoot_on_piece {s : ℂ} (hs : s ∈ hatSmallDomain) (i : Fin 8) :
    EqOn (fun t => hatAnnularRoot s (hatCoordinate i t)) (hatRoot i s) (Icc (0 : ℝ) 1) := by
  have step (j : Fin 8)
      (hb : hatAnnularRoot s (hatCoordinate j 0) = hatRoot j s 0) :
      EqOn (fun t => hatAnnularRoot s (hatCoordinate j t)) (hatRoot j s) (Icc (0 : ℝ) 1) := by
    apply continuous_square_root_unique
      (fun t ht => (hatAnnularRoot_analytic hs
        (hatCoordinate_annulus j ht)).continuousAt.comp_continuousWithinAt
        (hatCoordinate_continuous j).continuousWithinAt)
      (hatRoot_continuousOn j (hatSmall_subset_full hs))
      (fun t ht => hatRoot_ne_zero j (hatSmall_subset_full hs) ht) ?_ hb
    intro t ht
    change hatAnnularRoot s (hatCoordinate j t) ^ 2 = hatRoot j s t ^ 2
    rw [hatAnnularRoot_square hs (hatCoordinate_annulus j ht), hatRoot_square]
  have hj (j : Fin 7)
      (hh : EqOn (fun t => hatAnnularRoot s (hatCoordinate j.castSucc t))
        (hatRoot j.castSucc s) (Icc (0 : ℝ) 1)) :
      hatAnnularRoot s (hatCoordinate j.succ 0) = hatRoot j.succ s 0 := by
    have he : hatCoordinate j.succ 0 = hatCoordinate j.castSucc 1 := by
      rw [(hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2]
      rfl
    have heq : hatAnnularRoot s (hatCoordinate j.castSucc 1) = hatRoot j.castSucc s 1 :=
      hh (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    rw [he, heq, hatRoot_joins (hatSmall_subset_full hs)]
  have h0 := step 0 (by rw [(hatCoordinate_endpoints _).1]; exact hatAnnularRoot_base hs)
  have h1 := step 1 (hj 0 h0)
  have h2 := step 2 (hj 1 h1)
  have h3 := step 3 (hj 2 h2)
  have h4 := step 4 (hj 3 h3)
  have h5 := step 5 (hj 4 h4)
  have h6 := step 6 (hj 5 h5)
  have h7 := step 7 (hj 6 h6)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Continuous logarithms on the eight literal pieces.  The offsets record the
actual once-CCW traversal from angle pi to angle 3pi. -/
def hatLogSign : Fin 8 → ℂ := ![-1, -1, -1, 1, 1, 1, -1, -1]
def hatLogTurns : Fin 8 → ℝ := ![1, 1, 1, 2, 2, 2, 3, 3]
def hatLogCurve (i : Fin 8) (t : ℝ) : ℂ :=
  log (hatLogSign i * hatCoordinate i t) + (hatLogTurns i * Real.pi : ℂ) * I

def hatLogVelocity (i : Fin 8) (t : ℝ) : ℂ := hatVelocity i / hatCoordinate i t

lemma hatLog_slit (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatLogSign i * hatCoordinate i t ∈ slitPlane := by
  fin_cases i
  · apply Or.inl; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inr; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inr; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inl; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inr; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inr; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inl; norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
  · apply Or.inl
    norm_num [hatLogSign, hatCoordinate, hatVertex, mul_re, mul_im]
    linarith [ht.2]

lemma hatLogCurve_hasDerivAt (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatLogCurve i) (hatLogVelocity i t) t := by
  have hh := ((hatCoordinate_hasDerivAt i t).const_mul (hatLogSign i)).clog_real
    (hatLog_slit i ht)
  have hs : hatLogSign i ≠ 0 := by fin_cases i <;> norm_num [hatLogSign]
  have hz := hatAnnulus_ne_zero (hatCoordinate_annulus i ht)
  convert hh.add_const ((hatLogTurns i * Real.pi : ℂ) * I) using 1
  · rfl
  · dsimp only [hatLogVelocity]
    field_simp [hs, hz]

lemma hatLogCurve_exp (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    exp (hatLogCurve i t) = hatCoordinate i t := by
  rw [hatLogCurve, exp_add, exp_log (Complex.slitPlane_ne_zero (hatLog_slit i ht))]
  fin_cases i <;> norm_num [hatLogSign, hatLogTurns, mul_add, add_mul, Complex.exp_add,
    show (3 : ℂ) * Real.pi * I = Real.pi * I + 2 * Real.pi * I by ring]

lemma hatLogCurve_re (i : Fin 8) (t : ℝ) :
    (hatLogCurve i t).re = Real.log ‖hatCoordinate i t‖ := by
  have hs : ‖hatLogSign i‖ = 1 := by fin_cases i <;> norm_num [hatLogSign]
  simp [hatLogCurve, log_re, hs]

lemma complex_re_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun q => (f q).re) d.re t := by
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h using 1 <;> rfl
lemma complex_im_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun q => (f q).im) d.im t := by
  convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h using 1 <;> rfl

lemma log_neg_lower {z : ℂ} (hz : z.im < 0) : log (-z) = log z + Real.pi * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]
lemma log_neg_upper {z : ℂ} (hz : 0 < z.im) : log (-z) = log z - Real.pi * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

lemma hatLogCurve_joins (i : Fin 7) : hatLogCurve i.castSucc 1 = hatLogCurve i.succ 0 := by
  have hb : log (-(6 - 6 * I)) = log (6 - 6 * I) + Real.pi * I :=
    log_neg_lower (by norm_num)
  have ht : log (-(-6 + 6 * I)) = log (-6 + 6 * I) - Real.pi * I :=
    log_neg_upper (by norm_num)
  fin_cases i <;> norm_num [hatLogCurve, hatLogSign, hatLogTurns,
    (hatCoordinate_endpoints _).1, (hatCoordinate_endpoints _).2, hatVertex]
  · have he : 6 * I - 6 = -(6 - 6 * I) := by ring
    rw [he, hb]
    ring
  · have he : -(6 * I) + 6 = -(-6 + 6 * I) := by ring
    rw [he, ht]
    ring

lemma hatLogCurve_base : hatLogCurve 0 0 = Real.pi * I := by
  norm_num [hatLogCurve, hatLogSign, hatLogTurns, (hatCoordinate_endpoints _).1, hatVertex]
lemma hatLogCurve_end : hatLogCurve 7 1 = 3 * Real.pi * I := by
  norm_num [hatLogCurve, hatLogSign, hatLogTurns, (hatCoordinate_endpoints _).2, hatVertex]

/-- The real deformation parameter is smoothed into [0,1] by the already proved
contourWeight.  Every time slice is the genuine radial deformation of the hat. -/
def hatRadial (i : Fin 8) (l t : ℝ) : ℂ :=
  exp (((1 - contourWeight l) * (hatLogCurve i t).re : ℝ) +
    ((hatLogCurve i t).im : ℂ) * I)
def hatRadialD (i : Fin 8) (l t : ℝ) : ℂ :=
  ((1 - contourWeight l) * (hatLogVelocity i t).re : ℝ) +
    ((hatLogVelocity i t).im : ℂ) * I
def hatRadialV (i : Fin 8) (l t : ℝ) : ℂ := hatRadial i l t * hatRadialD i l t
def hatRadialA (i : Fin 8) (l t : ℝ) : ℂ :=
  hatRadial i l t * (-PainleveNativeExpandedLower.expandedWeightVelocity l *
    (hatLogCurve i t).re : ℝ)
def hatRadialAV (i : Fin 8) (l t : ℝ) : ℂ :=
  hatRadialA i l t * hatRadialD i l t + hatRadial i l t *
    (-PainleveNativeExpandedLower.expandedWeightVelocity l * (hatLogVelocity i t).re : ℝ)

lemma hatRadial_factor (i : Fin 8) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatRadial i l t = (Real.exp (-contourWeight l * (hatLogCurve i t).re) : ℂ) *
      hatCoordinate i t := by
  have he : (((1 - contourWeight l) * (hatLogCurve i t).re : ℝ) +
      ((hatLogCurve i t).im : ℂ) * I : ℂ) =
      (-contourWeight l * (hatLogCurve i t).re : ℝ) + hatLogCurve i t := by
    calc
      _ = (-contourWeight l * (hatLogCurve i t).re : ℝ) +
          ((hatLogCurve i t).re + ((hatLogCurve i t).im : ℂ) * I : ℂ) := by
        push_cast
        ring
      _ = _ := by rw [Complex.re_add_im]
  rw [hatRadial, he, exp_add, hatLogCurve_exp i ht, Complex.ofReal_exp]

lemma hatRadial_annulus (i : Fin 8) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatRadial i l t ∈ hatAnnulus := by
  have hu := hatCoordinate_annulus i ht
  have hw := contourWeight_mem l
  have hr : 0 ≤ (hatLogCurve i t).re := by
    rw [hatLogCurve_re]
    exact Real.log_nonneg hu.1
  have hq : Real.exp (-contourWeight l * (hatLogCurve i t).re) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.1) hr)
  have hq0 := Real.exp_pos (-contourWeight l * (hatLogCurve i t).re)
  constructor
  · rw [hatRadial, norm_exp]
    simp only [add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hw.2) hr)
  · rw [hatRadial_factor i l ht]
    rcases hu.2 with hx | hy
    · left
      simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hn : 0 ≤ (hatCoordinate i t).re
      · exact (show (-1 : ℝ) ≤ 0 by norm_num).trans (mul_nonneg hq0.le hn)
      · have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) (le_of_not_ge hn)
        nlinarith
    · right
      simpa only [mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
        mul_nonneg hq0.le hy

lemma hatRadial_initial (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatRadial i 0 t = hatCoordinate i t := by
  rw [hatRadial_factor i 0 ht, contourWeight_zero]
  simp

lemma hatRadial_l_hasDerivAt (i : Fin 8) (l t : ℝ) :
    HasDerivAt (fun q => hatRadial i q t) (hatRadialA i l t) l := by
  have hw := PainleveNativeExpandedLower.expandedWeight_hasDerivAt l
  have hE : HasDerivAt (fun q => (((1 - contourWeight q) * (hatLogCurve i t).re : ℝ) +
      ((hatLogCurve i t).im : ℂ) * I : ℂ))
      (-PainleveNativeExpandedLower.expandedWeightVelocity l * (hatLogCurve i t).re : ℝ) l := by
    convert (((hw.const_sub 1).mul_const (hatLogCurve i t).re).ofReal_comp.add_const
      (((hatLogCurve i t).im : ℂ) * I)) using 1
  convert hE.cexp using 1 <;> rfl

lemma hatRadial_t_hasDerivAt (i : Fin 8) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatRadial i l) (hatRadialV i l t) t := by
  have hh := hatLogCurve_hasDerivAt i ht
  have hr := ((complex_re_hasDerivAt hh).const_mul (1 - contourWeight l)).ofReal_comp
  have hi := (complex_im_hasDerivAt hh).ofReal_comp
  have hE : HasDerivAt (fun q => (((1 - contourWeight l) * (hatLogCurve i q).re : ℝ) +
      ((hatLogCurve i q).im : ℂ) * I : ℂ)) (hatRadialD i l t) t := by
    convert hr.add (hi.mul_const I) using 1
    rfl
  convert hE.cexp using 1 <;> rfl

lemma hatRadialV_l_hasDerivAt (i : Fin 8) (l t : ℝ) :
    HasDerivAt (fun q => hatRadialV i q t) (hatRadialAV i l t) l := by
  have hw := PainleveNativeExpandedLower.expandedWeight_hasDerivAt l
  have hD : HasDerivAt (fun q => hatRadialD i q t)
      (-PainleveNativeExpandedLower.expandedWeightVelocity l * (hatLogVelocity i t).re : ℝ) l := by
    convert (((hw.const_sub 1).mul_const (hatLogVelocity i t).re).ofReal_comp.add_const
      (((hatLogVelocity i t).im : ℂ) * I)) using 1
    rfl
  convert (hatRadial_l_hasDerivAt i l t).mul hD using 1 <;> rfl

lemma hatRadialA_t_hasDerivAt (i : Fin 8) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatRadialA i l) (hatRadialAV i l t) t := by
  have hr := ((complex_re_hasDerivAt (hatLogCurve_hasDerivAt i ht)).const_mul
    (-PainleveNativeExpandedLower.expandedWeightVelocity l)).ofReal_comp
  convert (hatRadial_t_hasDerivAt i l ht).mul hr using 1
  · rfl
  · dsimp only [hatRadialAV, hatRadialV, hatRadialA]
    ring

lemma hatAnnularRoot_square_of_ne_zero {s u : ℂ} (hs : s ∈ hatSmallDomain)
    (hu : u ≠ 0) : hatAnnularRoot s u ^ 2 = nativeCubic u s := by
  have hscale : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hatAnnularRoot, mul_pow, mul_pow, mul_pow, div_pow, hscale,
    lowerSqrt_square, lowerSqrt_square, lowerSqrt_square, nativeCubic_factor s u hs.1]
  field_simp [hu]

lemma hatRadial_components_continuous (i : Fin 8) :
    ContinuousOn (fun p : ℝ × ℝ => hatRadial i p.1 p.2) (univ ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => hatRadialV i p.1 p.2) (univ ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => hatRadialA i p.1 p.2) (univ ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => hatRadialAV i p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hL : ContinuousOn (fun p : ℝ × ℝ => hatLogCurve i p.2) (univ ×ˢ Icc 0 1) := by
    have hc : ContinuousOn (hatLogCurve i) (Icc (0 : ℝ) 1) :=
      fun t ht => (hatLogCurve_hasDerivAt i ht).continuousAt.continuousWithinAt
    exact hc.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hD : ContinuousOn (fun p : ℝ × ℝ => hatLogVelocity i p.2) (univ ×ˢ Icc 0 1) := by
    have hc : Continuous (fun p : ℝ × ℝ => hatCoordinate i p.2) :=
      (hatCoordinate_continuous i).comp continuous_snd
    exact continuousOn_const.div hc.continuousOn
      (fun p hp => hatAnnulus_ne_zero (hatCoordinate_annulus i hp.2))
  have hW : Continuous (fun p : ℝ × ℝ => contourWeight p.1) :=
    contourWeight_differentiable.continuous.comp continuous_fst
  have hW' : Continuous (fun p : ℝ × ℝ =>
      PainleveNativeExpandedLower.expandedWeightVelocity p.1) := by
    unfold PainleveNativeExpandedLower.expandedWeightVelocity
    fun_prop
  have hLr := Complex.continuous_re.comp_continuousOn hL
  have hLi := Complex.continuous_im.comp_continuousOn hL
  have hDr := Complex.continuous_re.comp_continuousOn hD
  have hDi := Complex.continuous_im.comp_continuousOn hD
  have hH : ContinuousOn (fun p : ℝ × ℝ => hatRadial i p.1 p.2) (univ ×ˢ Icc 0 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub hW.continuousOn).mul hLr)).add
      ((Complex.continuous_ofReal.comp_continuousOn hLi).mul continuousOn_const)).cexp
  have hQ : ContinuousOn (fun p : ℝ × ℝ => hatRadialD i p.1 p.2) (univ ×ˢ Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub hW.continuousOn).mul hDr)).add
      ((Complex.continuous_ofReal.comp_continuousOn hDi).mul continuousOn_const)
  have hA : ContinuousOn (fun p : ℝ × ℝ => hatRadialA i p.1 p.2) (univ ×ˢ Icc 0 1) :=
    hH.mul (Complex.continuous_ofReal.comp_continuousOn (hW'.continuousOn.neg.mul hLr))
  exact ⟨hH, hH.mul hQ, hA, (hA.mul hQ).add
    (hH.mul (Complex.continuous_ofReal.comp_continuousOn (hW'.continuousOn.neg.mul hDr)))⟩

def hatRadialRoot (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  hatAnnularRoot s (hatRadial i l t)
def hatRadialRL (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  (hatRadial i l t ^ 2 + 2 * hatRadial i l t) * hatRadialA i l t /
    (2 * hatRadialRoot i s l t)
def hatRadialRT (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  (hatRadial i l t ^ 2 + 2 * hatRadial i l t) * hatRadialV i l t /
    (2 * hatRadialRoot i s l t)
def hatRadialForm (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  hatRadialRoot i s l t * hatRadialV i l t
def hatRadialFormL (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  hatRadialRL i s l t * hatRadialV i l t + hatRadialRoot i s l t * hatRadialAV i l t
def hatRadialFlux (i : Fin 8) (s : ℂ) (l t : ℝ) : ℂ :=
  hatRadialRoot i s l t * hatRadialA i l t

lemma hatRadialRoot_nonzero (i : Fin 8) {s : ℂ} (hs : s ∈ hatSmallDomain)
    (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : hatRadialRoot i s l t ≠ 0 :=
  hatAnnularRoot_ne_zero hs (hatRadial_annulus i l ht)

lemma hatRadialRoot_jets (i : Fin 8) {s : ℂ} (hs : s ∈ hatSmallDomain)
    (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => hatRadialRoot i s q t) (hatRadialRL i s l t) l ∧
      HasDerivAt (hatRadialRoot i s l) (hatRadialRT i s l t) t := by
  have hR := (hatAnnularRoot_analytic hs
    (hatRadial_annulus i l ht)).differentiableAt.restrictScalars ℝ
  have hsq (q v : ℝ) : hatRadialRoot i s q v ^ 2 = nativeCubic (hatRadial i q v) s :=
    hatAnnularRoot_square_of_ne_zero hs (exp_ne_zero _)
  constructor
  · exact PainleveNativeExpandedLower.actualRoot_hasDerivAt_of_square
      (u := fun q => hatRadial i q t) (r := fun q => hatRadialRoot i s q t)
      (s := s) (x := l) (hatRadial_l_hasDerivAt i l t)
      (hR.comp l (f := fun q => hatRadial i q t)
        (hatRadial_l_hasDerivAt i l t).differentiableAt)
      (hatRadialRoot_nonzero i hs l ht) (fun q => hsq q t)
  · exact PainleveNativeExpandedLower.actualRoot_hasDerivAt_of_square
      (u := hatRadial i l) (r := hatRadialRoot i s l) (s := s) (x := t)
      (hatRadial_t_hasDerivAt i l ht)
      (hR.comp t (f := hatRadial i l) (hatRadial_t_hasDerivAt i l ht).differentiableAt)
      (hatRadialRoot_nonzero i hs l ht) (hsq l)

lemma hatRadialForm_l_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ hatSmallDomain)
    (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => hatRadialForm i s q t) (hatRadialFormL i s l t) l :=
  (hatRadialRoot_jets i hs l ht).1.mul (hatRadialV_l_hasDerivAt i l t)

lemma hatRadialFlux_t_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ hatSmallDomain)
    (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatRadialFlux i s l) (hatRadialFormL i s l t) t := by
  have he : hatRadialRL i s l t * hatRadialV i l t =
      hatRadialRT i s l t * hatRadialA i l t := by
    dsimp only [hatRadialRL, hatRadialRT]
    ring
  convert (hatRadialRoot_jets i hs l ht).2.mul (hatRadialA_t_hasDerivAt i l ht) using 1
  · rfl
  · exact congrArg (fun z => z + hatRadialRoot i s l t * hatRadialAV i l t) he

lemma hatRadial_forms_continuous (i : Fin 8) {s : ℂ} (hs : s ∈ hatSmallDomain) :
    ContinuousOn (fun p : ℝ × ℝ => hatRadialForm i s p.1 p.2) (univ ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => hatRadialFormL i s p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hc := hatRadial_components_continuous i
  have hR : ContinuousOn (fun p : ℝ × ℝ => hatRadialRoot i s p.1 p.2)
      (univ ×ˢ Icc 0 1) := fun p hp =>
    (hatAnnularRoot_analytic hs (hatRadial_annulus i p.1 hp.2)).continuousAt
      |>.comp_continuousWithinAt (f := fun p : ℝ × ℝ => hatRadial i p.1 p.2) (hc.1 p hp)
  have hRL : ContinuousOn (fun p : ℝ × ℝ => hatRadialRL i s p.1 p.2)
      (univ ×ˢ Icc 0 1) :=
    (((hc.1.pow 2).add (continuousOn_const.mul hc.1)).mul hc.2.2.1).div
      (continuousOn_const.mul hR)
      (fun p hp => mul_ne_zero (by norm_num) (hatRadialRoot_nonzero i hs p.1 hp.2))
  exact ⟨hR.mul hc.2.1, (hRL.mul hc.2.1).add (hR.mul hc.2.2.2)⟩

lemma hatRadial_joins (i : Fin 7) (l : ℝ) :
    hatRadial i.castSucc l 1 = hatRadial i.succ l 0 ∧
      hatRadialA i.castSucc l 1 = hatRadialA i.succ l 0 := by
  simp [hatRadialA, hatRadial, hatLogCurve_joins]

lemma hatRadialFlux_endpoint_sum {s : ℂ} (l : ℝ) :
    ∑ i : Fin 8, (hatRadialFlux i s l 1 - hatRadialFlux i s l 0) = 0 := by
  let V : Fin 8 → ℂ := fun i => hatRadialFlux i s l 0
  have hj (i : Fin 7) : hatRadialFlux i.castSucc s l 1 = V i.succ := by
    dsimp only [hatRadialFlux, hatRadialRoot, V]
    rw [(hatRadial_joins i l).1, (hatRadial_joins i l).2]
  have hb : V 0 = 0 := by simp [V, hatRadialFlux, hatRadialA, hatLogCurve_base]
  have he : hatRadialFlux (Fin.last 7) s l 1 = 0 := by
    simp [hatRadialFlux, hatRadialA, hatLogCurve_end]
  rw [Fin.sum_univ_castSucc]
  simp only [hj, he]
  change (∑ i : Fin 7, (V i.succ - V i.castSucc)) + (0 - V (Fin.last 7)) = 0
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ V
  have h2 := Fin.sum_univ_castSucc V
  linear_combination h2 - h1 - hb

lemma hatRadialV_initial (i : Fin 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hatRadialV i 0 t = hatVelocity i := by
  rw [hatRadialV, hatRadial_initial i ht]
  have he : hatRadialD i 0 t = hatLogVelocity i t := by
    simp [hatRadialD, contourWeight_zero, Complex.re_add_im]
  rw [he, hatLogVelocity]
  field_simp [hatAnnulus_ne_zero (hatCoordinate_annulus i ht)]

/-- Actual finite radial deformation; all mixed jets and closed flux are supplied above. -/
theorem actualHatPeriod_eq_projected {s : ℂ} (hs : s ∈ hatSmallDomain) :
    actualHatPeriod s = ∑ i : Fin 8, ∫ t : ℝ in (0 : ℝ)..1, hatRadialForm i s 1 t := by
  have he := actualCompactPiecesVariation_constant
    (fun i => (hatRadial_forms_continuous i hs).1)
    (fun i => (hatRadial_forms_continuous i hs).2)
    (fun i l t ht => hatRadialForm_l_hasDerivAt i hs l ht)
    (fun i l t ht => hatRadialFlux_t_hasDerivAt i hs l ht)
    (fun l => hatRadialFlux_endpoint_sum l) 0 1
  rw [← he]
  unfold actualHatPeriod hatPiecePeriod
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  rw [hatRadialForm, hatRadialRoot, hatRadial_initial i ht', hatRadialV_initial i ht']
  rw [show hatAnnularRoot s (hatCoordinate i t) = hatRoot i s t from
    hatAnnularRoot_on_piece hs i ht']

open PainleveNativeCircle

def hatAngularForm (s : ℂ) (theta : ℝ) : ℂ :=
  hatAnnularRoot s (exp ((theta : ℂ) * I)) * exp ((theta : ℂ) * I) * I
def hatAngularPrimitive (s : ℂ) (theta : ℝ) : ℂ :=
  ∫ v : ℝ in Real.pi..theta, hatAngularForm s v

lemma hat_unit_annulus (theta : ℝ) : exp ((theta : ℂ) * I) ∈ hatAnnulus := by
  have hn : ‖exp ((theta : ℂ) * I)‖ = 1 := by rw [norm_exp]; simp
  refine ⟨hn.ge, Or.inl ?_⟩
  have hh := (abs_le.mp (abs_re_le_norm (exp ((theta : ℂ) * I)))).1
  linarith

lemma hatAngularForm_continuous {s : ℂ} (hs : s ∈ hatSmallDomain) :
    Continuous (hatAngularForm s) := by
  have hc : Continuous (fun v : ℝ => exp ((v : ℂ) * I)) := by fun_prop
  have hR : Continuous (fun v : ℝ => hatAnnularRoot s (exp ((v : ℂ) * I))) :=
    continuous_iff_continuousAt.mpr fun v =>
      (hatAnnularRoot_analytic hs (hat_unit_annulus v)).continuousAt.comp
        (f := fun v : ℝ => exp ((v : ℂ) * I)) hc.continuousAt
  exact (hR.mul hc).mul continuous_const

lemma hatAngularPrimitive_hasDerivAt {s : ℂ} (hs : s ∈ hatSmallDomain) (theta : ℝ) :
    HasDerivAt (hatAngularPrimitive s) (hatAngularForm s theta) theta := by
  have hc := hatAngularForm_continuous hs
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma hatRadialForm_final (i : Fin 8) (s : ℂ) (t : ℝ) :
    hatRadialForm i s 1 t = hatAngularForm s (hatLogCurve i t).im * (hatLogVelocity i t).im := by
  simp only [hatRadialForm, hatRadialRoot, hatRadialV, hatRadialD, hatRadial,
    contourWeight_one, sub_self, zero_mul, Complex.ofReal_zero, zero_add, hatAngularForm]
  ring

/-- The ordinary interval FTC, kept abstract here to avoid unfolding all annular
radicals during elaboration of the real chain rule. -/
lemma complex_compact_integral_reparam (F : ℝ → ℂ) (hF : Continuous F)
    (beta d : ℝ → ℝ) (hd : ContinuousOn d (Icc (0 : ℝ) 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt beta (d t) t) (a : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, d t • F (beta t)) =
      (∫ v : ℝ in a..beta 1, F v) - ∫ v : ℝ in a..beta 0, F v := by
  have hc : ContinuousOn beta (Icc (0 : ℝ) 1) :=
    fun t ht => (hb t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => d t • F (beta t)) volume 0 1 :=
    (hd.smul (hF.comp_continuousOn hc)).intervalIntegrable_of_Icc (by norm_num)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ∫ v : ℝ in a..beta t, F v) ?_ hi
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  have hh := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable a (beta t))
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).scomp t (hb t ht')
  convert hh using 1
  rfl

lemma hatAngularPrimitive_piece {s : ℂ} (hs : s ∈ hatSmallDomain) (i : Fin 8) :
    (∫ t : ℝ in (0 : ℝ)..1, hatRadialForm i s 1 t) =
      hatAngularPrimitive s (hatLogCurve i 1).im -
        hatAngularPrimitive s (hatLogCurve i 0).im := by
  have hD : ContinuousOn (fun t => (hatLogVelocity i t).im) (Icc (0 : ℝ) 1) :=
    Complex.continuous_im.comp_continuousOn
      (continuousOn_const.div (hatCoordinate_continuous i).continuousOn
        (fun t ht => hatAnnulus_ne_zero (hatCoordinate_annulus i ht)))
  have hh := complex_compact_integral_reparam (hatAngularForm s) (hatAngularForm_continuous hs)
    (fun t => (hatLogCurve i t).im) (fun t => (hatLogVelocity i t).im) hD
    (fun t ht => complex_im_hasDerivAt (hatLogCurve_hasDerivAt i ht)) Real.pi
  rw [show (∫ t : ℝ in (0 : ℝ)..1, hatRadialForm i s 1 t) =
    ∫ t : ℝ in (0 : ℝ)..1, (hatLogVelocity i t).im •
      hatAngularForm s (hatLogCurve i t).im by
        apply intervalIntegral.integral_congr
        intro t _
        change hatRadialForm i s 1 t = (hatLogVelocity i t).im •
          hatAngularForm s (hatLogCurve i t).im
        rw [hatRadialForm_final, Complex.real_smul, mul_comm]]
  exact hh

/-- The logarithm offsets, not a winding premise, give the single positive revolution. -/
theorem actualHatPeriod_eq_angular {s : ℂ} (hs : s ∈ hatSmallDomain) :
    actualHatPeriod s = hatAngularPrimitive s (3 * Real.pi) := by
  rw [actualHatPeriod_eq_projected hs]
  simp_rw [hatAngularPrimitive_piece hs]
  let V : Fin 8 → ℂ := fun i => hatAngularPrimitive s (hatLogCurve i 0).im
  have hj (i : Fin 7) : hatAngularPrimitive s (hatLogCurve i.castSucc 1).im = V i.succ := by
    rw [hatLogCurve_joins]
  rw [Fin.sum_univ_castSucc]
  simp only [hj]
  change (∑ i : Fin 7, (V i.succ - V i.castSucc)) +
    (hatAngularPrimitive s (hatLogCurve 7 1).im - V (Fin.last 7)) = _
  have ht : (∑ i : Fin 7, (V i.succ - V i.castSucc)) = V (Fin.last 7) - V 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ V
    have h2 := Fin.sum_univ_castSucc V
    linear_combination h2 - h1
  rw [ht, hatLogCurve_end]
  have hb : V 0 = 0 := by simp [V, hatLogCurve_base, hatAngularPrimitive]
  rw [hb]
  norm_num

lemma hatSmallDomain_open : IsOpen hatSmallDomain :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)

lemma hatAngular_phase_shift (t : ℝ) :
    exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I) =
      circlePhase ((t + 1 / 2 : ℝ) : ℂ) := by
  unfold circlePhase
  congr 1
  push_cast
  ring

lemma hatAnnularRoot_on_shifted_circle {s : ℂ} (hs : s ∈ hatSmallDomain) :
    EqOn (fun t : ℝ => hatAnnularRoot s
      (exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I)))
      (fun t : ℝ => smallCircleRoot s ((t + 1 / 2 : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
  have hphase : circlePhase (1 / 2 : ℂ) = -1 := by
    unfold circlePhase
    convert exp_pi_mul_I using 1
    congr 1
    ring
  have hG : Continuous (fun t : ℝ => smallCircleRoot s ((t + 1 / 2 : ℝ) : ℂ)) :=
    (smallCircleRoot_real_continuous (hatSmall_subset_circle hs)).comp
      (continuous_id.add continuous_const)
  have hC : Continuous (fun t : ℝ => exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I)) := by
    fun_prop
  have hF : Continuous (fun t : ℝ => hatAnnularRoot s
      (exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hatAnnularRoot_analytic hs (hat_unit_annulus _)).continuousAt.comp
        (f := fun t : ℝ => exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I)) hC.continuousAt
  apply continuous_square_root_unique hF.continuousOn hG.continuousOn
    (fun t _ => smallCircleRoot_real_ne_zero (hatSmall_subset_circle hs) (t + 1 / 2))
  · intro t _
    rw [hatAnnularRoot_square hs (hat_unit_annulus _), smallCircleRoot_square,
      hatAngular_phase_shift]
  · norm_num only [mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    rw [exp_pi_mul_I, hatAnnularRoot_base hs, hatRoot_base_calibration]
    simp only [smallCircleRoot, smallCircleRadicand]
    change -sqrt (2 / 3 + s) = circlePhase (1 / 2 : ℂ) *
      sqrt (1 + circlePhase (1 / 2 : ℂ) / 3 + s / circlePhase (1 / 2 : ℂ) ^ 2)
    rw [hphase]
    norm_num

/-- The finite annular deformation and actual circular branch give the original
small-circle period, with the right-side calibration and positive orientation. -/
theorem actualHatPeriod_eq_smallCircle {s : ℂ} (hs : s ∈ hatSmallDomain) :
    actualHatPeriod s = nativeSmallCirclePeriod s := by
  rw [actualHatPeriod_eq_angular hs]
  have hsub : hatAngularPrimitive s (3 * Real.pi) =
      ∫ t : ℝ in (0 : ℝ)..1,
        (2 * Real.pi : ℝ) • hatAngularForm s (Real.pi + 2 * Real.pi * t) := by
    have hh := intervalIntegral.smul_integral_comp_mul_add
      (f := hatAngularForm s) (a := (0 : ℝ)) (b := (1 : ℝ)) (2 * Real.pi) Real.pi
    rw [← intervalIntegral.integral_smul] at hh
    unfold hatAngularPrimitive
    convert hh.symm using 1 <;> first | rfl | congr 1 <;> ring
  rw [hsub]
  have he : (∫ t : ℝ in (0 : ℝ)..1,
      (2 * Real.pi : ℝ) • hatAngularForm s (Real.pi + 2 * Real.pi * t)) =
      ∫ t : ℝ in (0 : ℝ)..1, smallCircleRoot s ((t + 1 / 2 : ℝ) : ℂ) *
        smallCircleVelocity ((t + 1 / 2 : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    change (2 * Real.pi : ℝ) • hatAngularForm s (Real.pi + 2 * Real.pi * t) =
      smallCircleRoot s ((t + 1 / 2 : ℝ) : ℂ) * smallCircleVelocity ((t + 1 / 2 : ℝ) : ℂ)
    rw [Complex.real_smul, hatAngularForm,
      show hatAnnularRoot s (exp (((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * I)) =
        smallCircleRoot s ((t + 1 / 2 : ℝ) : ℂ) from
          hatAnnularRoot_on_shifted_circle hs ht', hatAngular_phase_shift]
    unfold smallCircleVelocity
    push_cast
    ring
  rw [he]
  let f : ℝ → ℂ := fun t => smallCircleRoot s (t : ℂ) * smallCircleVelocity (t : ℂ)
  have hf : Function.Periodic f 1 := by
    intro t
    dsimp only [f, smallCircleVelocity]
    rw [Complex.ofReal_add, Complex.ofReal_one, smallCircleRoot_periodic, circlePhase_periodic]
  have hh := hf.intervalIntegral_add_eq (1 / 2) 0
  rw [intervalIntegral.integral_comp_add_right (f := f) (1 / 2)]
  simpa only [f, zero_add, nativeSmallCirclePeriod, add_comm] using hh

/-- A holomorphic germ of these same literal hat integrals, with the original
zero value and pi*i derivative.  This does not define an arbitrary PF solution. -/
theorem actualHatPeriod_normalized_germ :
    AnalyticAt ℂ nativeSmallCirclePeriod 0 ∧ nativeSmallCirclePeriod 0 = 0 ∧
      HasDerivAt nativeSmallCirclePeriod ((Real.pi : ℂ) * I) 0 ∧
      EqOn actualHatPeriod nativeSmallCirclePeriod hatSmallDomain :=
  ⟨nativeSmallCirclePeriod_analytic 0 smallCircleDomain_zero,
    nativeSmallCirclePeriod_zero, nativeSmallCirclePeriod_zero_hasDerivAt,
    fun _ hs => actualHatPeriod_eq_smallCircle hs⟩

/-- The actual normalized period has the original pi*i limit from the full upper half-plane. -/
theorem actualHatPeriod_div_parameter_limit :
    Tendsto (fun s : ℂ => actualHatPeriod s / s) (𝓝[{s : ℂ | 0 < s.im}] 0)
      (𝓝 ((Real.pi : ℂ) * I)) := by
  have hm : 𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ) ≤ 𝓝[≠] 0 := by
    apply nhdsWithin_mono
    intro s hs he
    have hh : s = 0 := he
    simp [hh] at hs
  have hh := nativeSmallCirclePeriod_zero_hasDerivAt.tendsto_slope.mono_left hm
  have hc : Tendsto (fun s : ℂ => nativeSmallCirclePeriod s / s)
      (𝓝[{s : ℂ | 0 < s.im}] 0) (𝓝 ((Real.pi : ℂ) * I)) := by
    have he : slope nativeSmallCirclePeriod 0 = fun s : ℂ => nativeSmallCirclePeriod s / s := by
      funext s
      rw [slope_def_field, nativeSmallCirclePeriod_zero]
      simp
    rw [he] at hh
    exact hh
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10000))]
    with s hs hb
  have he : s ∈ hatSmallDomain := ⟨hs, by simpa only [mem_ball, dist_zero_right] using hb⟩
  rw [actualHatPeriod_eq_smallCircle he]

end WP.Analysis.PainleveActualHat
