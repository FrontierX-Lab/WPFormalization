import Papers.WP.Proof.Analysis.Painleve.CCH.CardanoExactRoots
import Papers.WP.Proof.Analysis.Painleve.CCH.Note9FullLiftJets

/-! Exact root bounds and separation by the unchanged literal Note9 graph. -/
noncomputable section
namespace WP.Analysis.PainleveOriginalContour
open Complex Set PainleveNativeElliptic PainleveCardano PainleveNativeNote9Graph
open PainleveNote9FullDomain

/-- Original Lemma8(iv), directly for all actual roots, including real boundary parameters. -/
lemma nativeCubic_root_norm_lt_399 {s u : ℂ} (hs : ‖s‖ < 21 / 4)
    (hu : nativeCubic u s = 0) : ‖u‖ < 399 / 100 := by
  have he : u ^ 2 * (u + 3) = -3 * s := by
    dsimp only [nativeCubic] at hu
    linear_combination 3 * hu
  have hn := congrArg norm he
  norm_num only [norm_mul, norm_pow, norm_neg, norm_ofNat] at hn
  have ht : ‖u‖ ≤ ‖u + 3‖ + 3 := by
    have hh := norm_sub_le (u + 3) (3 : ℂ)
    norm_num at hh
    simpa using hh
  by_contra! h
  have hu2 : (399 / 100 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith
  have hu3 : (99 / 100 : ℝ) ≤ ‖u + 3‖ := by linarith
  have hprod := mul_le_mul hu2 hu3 (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by positivity : 0 ≤ ‖u‖ ^ 2)
  nlinarith

lemma nativeCubic_root_norm_lt_four {s u : ℂ} (hs : ‖s‖ < 21 / 4)
    (hu : nativeCubic u s = 0) : ‖u‖ < 4 := by
  linarith [nativeCubic_root_norm_lt_399 hs hu]

/-- A global continuous extension, exactly equal to all six original linear pieces. -/
def note9GraphHeight (x : ℝ) : ℝ :=
  (max (x + 4) 0 - max (x + 3) 0) / 3 - max (x + 7 / 3) 0 +
    2 * max (x + 1) 0 - (18 / 17) * max (x - 1 / 3) 0 + (1 / 17) * max (x - 6) 0

lemma note9GraphHeight_continuous : Continuous note9GraphHeight := by
  unfold note9GraphHeight
  fun_prop

lemma note9GraphHeight_piece (i : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (note9X i.castSucc) (note9X i.succ)) :
    note9GraphHeight x = note9F i x := by
  fin_cases i <;> norm_num [note9X, note9F] at hx ⊢ <;>
    simp only [note9GraphHeight]
  all_goals
    repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
    ring

lemma note9GraphHeight_nonneg_left {x : ℝ} (hx : x ≤ -2) : 0 ≤ note9GraphHeight x := by
  simp only [note9GraphHeight, max_def]
  split_ifs <;> linarith

lemma note9GraphHeight_nonneg_right {x : ℝ} (hx : 0 ≤ x) : 0 ≤ note9GraphHeight x := by
  simp only [note9GraphHeight, max_def]
  split_ifs <;> linarith

lemma note9GraphHeight_index {x : ℝ} (hx : x ∈ Icc (-6 : ℝ) 6) :
    ∃ i : Fin 6, x ∈ Icc (note9X i.castSucc) (note9X i.succ) := by
  by_cases h0 : x ≤ -4
  · exact ⟨0, by norm_num [note9X]; exact ⟨hx.1, h0⟩⟩
  by_cases h1 : x ≤ -3
  · exact ⟨1, by norm_num [note9X]; exact ⟨by linarith, h1⟩⟩
  by_cases h2 : x ≤ -7 / 3
  · exact ⟨2, by norm_num [note9X]; exact ⟨by linarith, by linarith⟩⟩
  by_cases h3 : x ≤ -1
  · exact ⟨3, by norm_num [note9X]; exact ⟨by linarith, h3⟩⟩
  by_cases h4 : x ≤ 1 / 3
  · exact ⟨4, by norm_num [note9X]; exact ⟨by linarith, h4⟩⟩
  exact ⟨5, by norm_num [note9X]; exact ⟨by linarith, hx.2⟩⟩

lemma nativeCubic_im_components (u s : ℂ) :
    (nativeCubic u s).im = u.im * (u.re * (u.re + 2) - u.im ^ 2 / 3) + s.im := by
  simp [nativeCubic, pow_succ, mul_re, mul_im]
  ring

lemma nativeCubic_upper_root_above_graph {s u : ℂ} (hs : s ∈ note9FullDomain)
    (hu : nativeCubic u s = 0) (hy : 0 < u.im) :
    note9GraphHeight u.re < u.im := by
  have hn := nativeCubic_root_norm_lt_four hs.2 hu
  have hx : u.re ∈ Icc (-6 : ℝ) 6 := by
    have ha := abs_le.mp (Complex.abs_re_le_norm u)
    constructor <;> linarith [ha.1, ha.2]
  by_contra! hle
  have hf : 0 < note9GraphHeight u.re := lt_of_lt_of_le hy hle
  obtain ⟨i, hi⟩ := note9GraphHeight_index hx
  have hh := note9_cubic_factor_nonneg i hi (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [← note9GraphHeight_piece i hi] at hh
  norm_num only [one_mul, one_pow] at hh
  have hb : 0 ≤ u.re * (u.re + 2) - note9GraphHeight u.re ^ 2 / 3 :=
    nonneg_of_mul_nonneg_right hh hf
  have hsq : u.im ^ 2 ≤ note9GraphHeight u.re ^ 2 := by nlinarith
  have hg : 0 ≤ u.re * (u.re + 2) - u.im ^ 2 / 3 := by nlinarith
  have he := congrArg Complex.im hu
  rw [nativeCubic_im_components, zero_im] at he
  nlinarith [mul_nonneg hy.le hg, hs.1]

lemma nativeRoot1_below_graph {s : ℂ} (hs : s ∈ note9FullDomain) :
    (nativeRoot1 s).im < note9GraphHeight (nativeRoot1 s).re := by
  have hu : s ∈ upperParameterDomain := hs.1
  have hl := cardanoRoot_two_location hu
  have hg := note9GraphHeight_nonneg_left hl.1.le
  exact lt_of_lt_of_le hl.2 hg

lemma nativeRoot2_above_graph {s : ℂ} (hs : s ∈ note9FullDomain) :
    note9GraphHeight (nativeRoot2 s).re < (nativeRoot2 s).im := by
  exact nativeCubic_upper_root_above_graph hs (cardanoRoot_equation 1 hs.1)
    (cardanoRoot_one_location hs.1)

lemma nativeRoot3_below_graph {s : ℂ} (hs : s ∈ note9FullDomain) :
    (nativeRoot3 s).im < note9GraphHeight (nativeRoot3 s).re := by
  have hl := cardanoRoot_zero_location (show s ∈ upperParameterDomain from hs.1)
  exact lt_of_lt_of_le hl.2 (note9GraphHeight_nonneg_right hl.1.le)

lemma negative_real_parameter_root_left_bound {sigma r : ℝ}
    (hs : sigma ∈ Ioo (-4 / 3 : ℝ) 0) (hr : nativeCubic (r : ℂ) sigma = 0) : -4 < r := by
  have hsn : ‖(sigma : ℂ)‖ < 21 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hs.2]
    linarith [hs.1]
  have hn := nativeCubic_root_norm_lt_four hsn hr
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  linarith [(abs_lt.mp hn).1]

end WP.Analysis.PainleveOriginalContour
