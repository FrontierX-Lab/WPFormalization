import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPieceVariationFTC

/-! A genuine expanding lower contour, with the same fixed upper energy.
The real smooth weight gives the prescribed endpoints while staying in [0,1]. -/
noncomputable section
namespace WP.Analysis.PainleveNativeExpandedLower
open Complex Set Filter PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation
open scoped Topology

def expandedA (x : ℝ) : ℝ := -4 - 2 * contourWeight x
def expandedB (x : ℝ) : ℝ := 1 + 5 * contourWeight x
def expandedCenter (x : ℝ) : ℝ := (expandedA x + expandedB x) / 2
def expandedRadius (x : ℝ) : ℝ := (expandedB x - expandedA x) / 2

def expandedLine (x p : ℝ) : ℂ := ↑(expandedA x + (expandedB x - expandedA x) * p)
def expandedArc (x p : ℝ) : ℂ :=
  (expandedCenter x : ℂ) + (expandedRadius x : ℂ) * lowerArcPhase (p : ℂ)
def expandedAuxRadicand (x p : ℝ) : ℂ :=
  (expandedRadius x : ℂ) + ((expandedCenter x : ℂ) + 3) * exp (((Real.pi : ℂ) * I) * p)
def expandedAuxRoot (x p : ℝ) : ℂ :=
  exp (-((Real.pi : ℂ) * I) * p / 2) * sqrt (expandedAuxRadicand x p)
def expandedReferenceRoot (x p : ℝ) : ℂ :=
  -expandedArc x p * expandedAuxRoot x p / ((Real.sqrt 3 : ℝ) : ℂ)
def expandedRatio (s : ℂ) (x p : ℝ) : ℂ :=
  nativeCubic (expandedArc x p) s / nativeCubic (expandedArc x p) 0
def expandedArcRoot (s : ℂ) (x p : ℝ) : ℂ :=
  expandedReferenceRoot x p * sqrt (expandedRatio s x p)
def expandedLineRoot (s : ℂ) (x p : ℝ) : ℂ := -sqrt (nativeCubic (expandedLine x p) s)

lemma expanded_real_bounds (x : ℝ) :
    expandedA x ≤ -4 ∧ 1 ≤ expandedB x ∧ expandedCenter x ≤ 0 ∧
      0 < expandedCenter x + 3 ∧ 0 < expandedRadius x ∧
      1 ≤ expandedRadius x + expandedCenter x ∧
      1 ≤ expandedRadius x - (expandedCenter x + 3) := by
  have h := contourWeight_mem x
  dsimp [expandedA, expandedB, expandedCenter, expandedRadius]
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.2]
  constructor
  · linarith [h.1]
  constructor
  · linarith [h.1]
  constructor <;> linarith [h.1]

lemma expandedLine_cubic_im (s : ℂ) (x p : ℝ) :
    (nativeCubic (expandedLine x p) s).im = s.im := by
  simp [expandedLine, nativeCubic, Complex.mul_im, Complex.mul_re, pow_succ]

lemma expandedLineRoot_square (s : ℂ) (x p : ℝ) :
    expandedLineRoot s x p ^ 2 = nativeCubic (expandedLine x p) s := by
  rw [expandedLineRoot, neg_sq, lowerSqrt_square]

lemma expandedLineRoot_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    expandedLineRoot s x p ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (expandedLineRoot_square s x p)
  rw [he, zero_pow (by norm_num), expandedLine_cubic_im, zero_im] at hh
  linarith [hs.1]

lemma expandedArc_norm_lower (x p : ℝ) : 1 ≤ ‖expandedArc x p‖ := by
  have hb := expanded_real_bounds x
  have he : expandedArc x p = (expandedRadius x : ℂ) * lowerArcPhase (p : ℂ) -
      (-(expandedCenter x : ℂ)) := by unfold expandedArc; ring
  have hh := norm_sub_norm_le ((expandedRadius x : ℂ) * lowerArcPhase (p : ℂ))
    (-(expandedCenter x : ℂ))
  rw [norm_mul, lowerArcPhase_real_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb.2.2.2.2.1, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos hb.2.2.1, mul_one, ← he] at hh
  linarith [hb.2.2.2.2.2.1]

lemma expandedArc_shift_norm_lower (x p : ℝ) : 1 ≤ ‖expandedArc x p + 3‖ := by
  have hb := expanded_real_bounds x
  have he : expandedArc x p + 3 = (expandedRadius x : ℂ) * lowerArcPhase (p : ℂ) -
      (-((expandedCenter x : ℂ) + 3)) := by unfold expandedArc; ring
  have hh := norm_sub_norm_le ((expandedRadius x : ℂ) * lowerArcPhase (p : ℂ))
    (-((expandedCenter x : ℂ) + 3))
  have hc : ‖(expandedCenter x : ℂ) + 3‖ = expandedCenter x + 3 := by
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb.2.2.2.1]
  rw [norm_mul, lowerArcPhase_real_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb.2.2.2.2.1, norm_neg, hc, mul_one, ← he] at hh
  linarith [hb.2.2.2.2.2.2]

lemma expanded_cubic_norm_lower (x p : ℝ) :
    (1 / 3 : ℝ) ≤ ‖nativeCubic (expandedArc x p) 0‖ := by
  have he (u : ℂ) : nativeCubic u 0 = u ^ 2 * (u + 3) / 3 := by
    unfold nativeCubic
    ring
  rw [he, norm_div, norm_mul, norm_pow]
  norm_num
  have h1 := expandedArc_norm_lower x p
  have h2 := expandedArc_shift_norm_lower x p
  nlinarith [sq_nonneg (‖expandedArc x p‖ - 1),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖expandedArc x p‖)]

lemma expanded_cubic_ne_zero (x p : ℝ) : nativeCubic (expandedArc x p) 0 ≠ 0 := by
  intro he
  have hh := expanded_cubic_norm_lower x p
  rw [he, norm_zero] at hh
  norm_num at hh

lemma expandedRatio_real_lower {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    (1 / 2 : ℝ) < (expandedRatio s x p).re := by
  have hd := expanded_cubic_norm_lower x p
  have hn : ‖s / nativeCubic (expandedArc x p) 0‖ < (1 / 2 : ℝ) := by
    rw [norm_div]
    apply (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
    nlinarith [hs.2]
  have hr := (abs_le.mp (abs_re_le_norm (s / nativeCubic (expandedArc x p) 0))).1
  have he : expandedRatio s x p = 1 + s / nativeCubic (expandedArc x p) 0 := by
    unfold expandedRatio
    have hp : nativeCubic (expandedArc x p) s = nativeCubic (expandedArc x p) 0 + s := by
      unfold nativeCubic
      ring
    rw [hp, add_div, div_self (expanded_cubic_ne_zero x p)]
  rw [he]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma expandedAuxRadicand_real_pos (x p : ℝ) : 0 < (expandedAuxRadicand x p).re := by
  have hn : ‖exp (((Real.pi : ℂ) * I) * (p : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hr := (abs_le.mp ((abs_re_le_norm
    (exp (((Real.pi : ℂ) * I) * (p : ℂ)))).trans_eq hn)).1
  have hb := expanded_real_bounds x
  have hm := mul_le_mul_of_nonneg_left hr (le_of_lt hb.2.2.2.1)
  norm_num [expandedAuxRadicand, Complex.mul_re]
  linarith [hb.2.2.2.2.2.2]

lemma expandedAuxRoot_square (x p : ℝ) :
    expandedAuxRoot x p ^ 2 = expandedArc x p + 3 := by
  have hp : exp (-((Real.pi : ℂ) * I) * (p : ℂ) / 2) ^ 2 = lowerArcPhase (p : ℂ) := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have hi : lowerArcPhase (p : ℂ) * exp (((Real.pi : ℂ) * I) * (p : ℂ)) = 1 := by
    unfold lowerArcPhase
    rw [← Complex.exp_add]
    simp
  unfold expandedAuxRoot
  rw [mul_pow, hp, lowerSqrt_square]
  unfold expandedAuxRadicand expandedArc
  linear_combination ((expandedCenter x : ℂ) + 3) * hi

lemma expandedReferenceRoot_square (x p : ℝ) :
    expandedReferenceRoot x p ^ 2 = nativeCubic (expandedArc x p) 0 := by
  unfold expandedReferenceRoot
  rw [div_pow, mul_pow, neg_sq, expandedAuxRoot_square, native_vertical_scale_sq]
  unfold nativeCubic
  ring

lemma expandedArcRoot_square (s : ℂ) (x p : ℝ) :
    expandedArcRoot s x p ^ 2 = nativeCubic (expandedArc x p) s := by
  unfold expandedArcRoot
  rw [mul_pow, lowerSqrt_square, expandedReferenceRoot_square, expandedRatio]
  field_simp [expanded_cubic_ne_zero x p]

lemma expandedArcRoot_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    expandedArcRoot s x p ≠ 0 := by
  intro he
  have hsq := expandedArcRoot_square s x p
  rw [he, zero_pow (by norm_num)] at hsq
  have hp : nativeCubic (expandedArc x p) 0 = -s := by
    unfold nativeCubic at hsq ⊢
    linear_combination -hsq
  have hn := expanded_cubic_norm_lower x p
  rw [hp, norm_neg] at hn
  linarith [hs.2]

lemma expanded_coordinates_endpoints (x : ℝ) :
    expandedLine x 0 = (expandedA x : ℂ) ∧ expandedLine x 1 = (expandedB x : ℂ) ∧
      expandedArc x 0 = (expandedB x : ℂ) ∧ expandedArc x 1 = (expandedA x : ℂ) := by
  refine ⟨by simp [expandedLine], by simp [expandedLine], ?_, ?_⟩
  · simp only [expandedArc, Complex.ofReal_zero, lowerArcPhase_zero, mul_one]
    dsimp [expandedCenter, expandedRadius]
    push_cast
    ring
  · simp only [expandedArc, Complex.ofReal_one, lowerArcPhase_one, mul_neg_one]
    dsimp [expandedCenter, expandedRadius]
    push_cast
    ring

end WP.Analysis.PainleveNativeExpandedLower
