import Papers.WP.Proof.Analysis.Painleve.CCH.NativeWeierstrassFamily

/-! An explicit clockwise lower contour candidate: the real segment -4 to 1,
then the lower half-circle centered at -3/2. It is not identified with paper C. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def lowerContourDomain : Set ℂ := {s | 0 < s.im ∧ ‖s‖ < 1 / 6}

def lowerLineCoordinate (z : ℂ) : ℂ := -4 + 5 * z

def lowerArcPhase (z : ℂ) : ℂ := exp (-((Real.pi : ℂ) * I) * z)

def lowerArcCoordinate (z : ℂ) : ℂ := -3 / 2 + (5 / 2 : ℂ) * lowerArcPhase z

def lowerLineVelocity (_z : ℂ) : ℂ := 5

def lowerArcVelocity (z : ℂ) : ℂ :=
  (5 / 2 : ℂ) * (-((Real.pi : ℂ) * I)) * lowerArcPhase z

def lowerArcRatio (s z : ℂ) : ℂ :=
  nativeCubic (lowerArcCoordinate z) s / nativeCubic (lowerArcCoordinate z) 0

lemma lowerLine_hasDerivAt (z : ℂ) :
    HasDerivAt lowerLineCoordinate (lowerLineVelocity z) z := by
  change HasDerivAt (fun w : ℂ => (-4 : ℂ) + (5 : ℂ) * w) (5 : ℂ) z
  have hm : HasDerivAt (fun w : ℂ => (5 : ℂ) * w) (5 : ℂ) z :=
    hasDerivAt_const_mul (5 : ℂ)
  exact hm.const_add (-4 : ℂ)

lemma lowerArcPhase_hasDerivAt (z : ℂ) :
    HasDerivAt lowerArcPhase (-((Real.pi : ℂ) * I) * lowerArcPhase z) z := by
  have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
  have hh := (hid.const_mul (-((Real.pi : ℂ) * I))).cexp
  convert hh using 1
  · rfl
  · dsimp [lowerArcPhase]
    ring

lemma lowerArc_hasDerivAt (z : ℂ) :
    HasDerivAt lowerArcCoordinate (lowerArcVelocity z) z := by
  have hh := ((lowerArcPhase_hasDerivAt z).const_mul (5 / 2 : ℂ)).const_add (-3 / 2)
  convert hh using 1
  · rfl
  · dsimp [lowerArcVelocity]
    ring

lemma lowerArcPhase_real_norm (t : ℝ) : ‖lowerArcPhase (t : ℂ)‖ = 1 := by
  rw [lowerArcPhase, Complex.norm_exp]
  simp

lemma lowerArcPhase_zero : lowerArcPhase 0 = 1 := by simp [lowerArcPhase]

lemma lowerArcPhase_one : lowerArcPhase 1 = -1 := by
  simp only [lowerArcPhase, mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma lowerLine_endpoints : lowerLineCoordinate 0 = -4 ∧ lowerLineCoordinate 1 = 1 := by
  norm_num [lowerLineCoordinate]

lemma lowerArc_endpoints : lowerArcCoordinate 0 = 1 ∧ lowerArcCoordinate 1 = -4 := by
  norm_num [lowerArcCoordinate, lowerArcPhase_zero, lowerArcPhase_one]

lemma lowerLine_cubic_im (s : ℂ) (t : ℝ) :
    (nativeCubic (lowerLineCoordinate (t : ℂ)) s).im = s.im := by
  simp [lowerLineCoordinate, nativeCubic, Complex.mul_im, Complex.mul_re,
    pow_succ]

lemma lowerLine_cubic_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    nativeCubic (lowerLineCoordinate (t : ℂ)) s ≠ 0 := by
  intro he
  have hh := lowerLine_cubic_im s t
  rw [he] at hh
  have hi := hs.1
  simp only [zero_im] at hh
  linarith

lemma lowerArc_norm_lower (t : ℝ) : 1 ≤ ‖lowerArcCoordinate (t : ℂ)‖ := by
  have he : lowerArcCoordinate (t : ℂ) = (5 / 2 : ℂ) * lowerArcPhase (t : ℂ) - 3 / 2 := by
    unfold lowerArcCoordinate
    ring
  have hh := norm_sub_norm_le ((5 / 2 : ℂ) * lowerArcPhase (t : ℂ)) (3 / 2 : ℂ)
  rw [norm_mul, lowerArcPhase_real_norm] at hh
  norm_num at hh
  simpa only [he] using hh

lemma lowerArc_shift_norm_lower (t : ℝ) : 1 ≤ ‖lowerArcCoordinate (t : ℂ) + 3‖ := by
  have he : lowerArcCoordinate (t : ℂ) + 3 =
      (5 / 2 : ℂ) * lowerArcPhase (t : ℂ) - (-3 / 2 : ℂ) := by
    unfold lowerArcCoordinate
    ring
  have hh := norm_sub_norm_le ((5 / 2 : ℂ) * lowerArcPhase (t : ℂ)) (-3 / 2 : ℂ)
  rw [norm_mul, lowerArcPhase_real_norm] at hh
  norm_num at hh
  rw [he]
  simpa only [neg_div, sub_neg_eq_add] using hh

lemma lowerArc_cubic_zero_norm_lower (t : ℝ) :
    (1 / 3 : ℝ) ≤ ‖nativeCubic (lowerArcCoordinate (t : ℂ)) 0‖ := by
  have he (u : ℂ) : nativeCubic u 0 = u ^ 2 * (u + 3) / 3 := by
    unfold nativeCubic
    ring
  rw [he, norm_div, norm_mul, norm_pow]
  norm_num
  have h1 := lowerArc_norm_lower t
  have h2 := lowerArc_shift_norm_lower t
  nlinarith [sq_nonneg (‖lowerArcCoordinate (t : ℂ)‖ - 1),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖lowerArcCoordinate (t : ℂ)‖)]

lemma lowerArc_cubic_zero_ne_zero (t : ℝ) :
    nativeCubic (lowerArcCoordinate (t : ℂ)) 0 ≠ 0 := by
  intro he
  have hh := lowerArc_cubic_zero_norm_lower t
  rw [he, norm_zero] at hh
  norm_num at hh

lemma lowerArcRatio_eq (s : ℂ) (t : ℝ) :
    lowerArcRatio s (t : ℂ) = 1 + s / nativeCubic (lowerArcCoordinate (t : ℂ)) 0 := by
  unfold lowerArcRatio
  have he (u : ℂ) : nativeCubic u s = nativeCubic u 0 + s := by
    unfold nativeCubic
    ring
  rw [he, add_div, div_self (lowerArc_cubic_zero_ne_zero t)]

lemma lowerArcRatio_real_lower {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    (1 / 2 : ℝ) < (lowerArcRatio s (t : ℂ)).re := by
  have hd := lowerArc_cubic_zero_norm_lower t
  have hn : ‖s / nativeCubic (lowerArcCoordinate (t : ℂ)) 0‖ < (1 / 2 : ℝ) := by
    rw [norm_div]
    apply (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
    nlinarith [hs.2]
  have hr := (abs_le.mp (abs_re_le_norm
    (s / nativeCubic (lowerArcCoordinate (t : ℂ)) 0))).1
  rw [lowerArcRatio_eq]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma lowerArcRatio_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    lowerArcRatio s (t : ℂ) ≠ 0 := by
  intro he
  have hh := lowerArcRatio_real_lower hs t
  rw [he] at hh
  norm_num at hh

end WP.Analysis.PainleveNativeLowerContour
