import Papers.WP.Proof.Analysis.Painleve.CCH.Note9BasedPartialTransport

noncomputable section
namespace WP.Analysis.PainleveLongPartial
open Complex Set Filter Metric MeasureTheory
open WP.Analysis.PainleveNativeElliptic WP.Analysis.PainleveNativeLowerContour
open WP.Analysis.PainleveNativeExpandedLower WP.Analysis.PainleveNativeNote9Graph
open WP.Analysis.PainleveNativeContourVariation WP.Analysis.PainleveNote9FullDomain
open WP.Analysis.PainleveOriginalContour
open scoped Topology

abbrev prefixIndex (i : Fin 4) : Fin 7 := i.castLE (by decide)
abbrev prefixU (i : Fin 4) (p : ℝ) : ℂ := positivePieceCoordinate (prefixIndex i) p
abbrev prefixR (i : Fin 4) (s : ℂ) (p : ℝ) : ℂ := positivePieceRoot (prefixIndex i) s p
abbrev prefixVelocity (i : Fin 4) (p : ℝ) : ℂ := positivePieceVelocity (prefixIndex i) p

def prefixEnd (i : Fin 4) : ℝ := if i = 3 then 1 / 4 else 1

def zeroAux (i : Fin 4) (p : ℝ) : ℂ :=
  if i = 0 then -I * (Real.sqrt (1 + 2 * p) : ℂ)
  else if i = 1 then expandedAuxRoot 1 (1 - p)
  else sqrt (prefixU i p + 3)

lemma prefixU_zero (p : ℝ) : prefixU 0 p = -4 - 2 * (p : ℂ) := by
  change note9Point 0 1 (1 - p) = _
  norm_num [note9Point, note9Real, note9Height, note9X, note9Y]
  ring

lemma prefixU_one (p : ℝ) : prefixU 1 p = expandedArc 1 (1 - p) := rfl
lemma prefixU_two (p : ℝ) : prefixU 2 p = note9Point 5 1 (1 - p) := rfl
lemma prefixU_three (p : ℝ) : prefixU 3 p = ((1 - 4 * p : ℝ) : ℂ) / 3 * (1 + I) := by
  change note9Point 4 1 (1 - p) = _
  norm_num [note9Point, note9Real, note9Height, note9X, note9Y, contourWeight_one]
  ring

lemma prefixU_at_critical : prefixU 3 (1 / 4) = 0 := by rw [prefixU_three]; norm_num

lemma zeroAux_zero (p : ℝ) : zeroAux 0 p = -I * (Real.sqrt (1 + 2 * p) : ℂ) := by
  norm_num [zeroAux]
lemma zeroAux_one (p : ℝ) : zeroAux 1 p = expandedAuxRoot 1 (1 - p) := by
  norm_num [zeroAux]
lemma zeroAux_two (p : ℝ) : zeroAux 2 p = sqrt (prefixU 2 p + 3) := by
  norm_num [zeroAux]
lemma zeroAux_three (p : ℝ) : zeroAux 3 p = sqrt (prefixU 3 p + 3) := by
  norm_num [zeroAux]

lemma prefixR_zero (s : ℂ) (p : ℝ) : prefixR 0 s p = sqrt (nativeCubic (prefixU 0 p) s) := by
  change -(-sqrt (nativeCubic (note9Point 0 1 (1 - p)) s)) = _
  exact neg_neg _
lemma prefixR_two (s : ℂ) (p : ℝ) : prefixR 2 s p = sqrt (nativeCubic (prefixU 2 p) s) := by
  change -(-sqrt (nativeCubic (note9Point 5 1 (1 - p)) s)) = _
  exact neg_neg _
lemma prefixR_three (s : ℂ) (p : ℝ) : prefixR 3 s p = sqrt (nativeCubic (prefixU 3 p) s) := by
  change -(-sqrt (nativeCubic (note9Point 4 1 (1 - p)) s)) = _
  exact neg_neg _

lemma zeroAux_square_of_pos (i : Fin 4) {p : ℝ} (hp : 0 < 1 + 2 * p) :
    zeroAux i p ^ 2 = prefixU i p + 3 := by
  fin_cases i
  · change zeroAux 0 p ^ 2 = prefixU 0 p + 3
    simp only [zeroAux_zero, prefixU_zero, mul_pow]
    have hs : (Real.sqrt (1 + 2 * p) : ℂ) ^ 2 = ((1 + 2 * p : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hp.le
    rw [hs]
    norm_num
    ring
  · change zeroAux 1 p ^ 2 = prefixU 1 p + 3
    rw [zeroAux_one, prefixU_one]
    exact expandedAuxRoot_square 1 (1 - p)
  · change zeroAux 2 p ^ 2 = prefixU 2 p + 3
    rw [zeroAux_two]
    exact lowerSqrt_square _
  · change zeroAux 3 p ^ 2 = prefixU 3 p + 3
    rw [zeroAux_three]
    exact lowerSqrt_square _

lemma zeroAux_square (i : Fin 4) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) :
    zeroAux i p ^ 2 = prefixU i p + 3 :=
  zeroAux_square_of_pos i (by linarith [hp.1])

lemma right_wedge_root {u : ℂ} (hy : 0 ≤ u.im) (hxy : u.im ≤ u.re) :
    sqrt (nativeCubic u 0) = u * sqrt (u + 3) / (Real.sqrt 3 : ℂ) := by
  let v := sqrt (u + 3)
  have hv : v ^ 2 = u + 3 := lowerSqrt_square _
  have hre : 0 ≤ v.re := by
    rw [show v = lowerUpperSqrtFormula (u + 3) from
      lowerSqrt_eq_upperFormula (by simpa using hy)]
    simpa [lowerUpperSqrtFormula] using Real.sqrt_nonneg ((‖u + 3‖ + (u + 3).re) / 2)
  have him : 0 ≤ v.im := by
    rw [show v = lowerUpperSqrtFormula (u + 3) from
      lowerSqrt_eq_upperFormula (by simpa using hy)]
    simpa [lowerUpperSqrtFormula] using Real.sqrt_nonneg ((‖u + 3‖ - (u + 3).re) / 2)
  have hdiff : v.im ≤ v.re := by
    have hh := congrArg Complex.re hv
    simp only [pow_two, Complex.mul_re, Complex.add_re] at hh
    norm_num at hh
    nlinarith
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw : (u * v / (Real.sqrt 3 : ℂ)) ^ 2 = nativeCubic u 0 := by
    rw [div_pow, mul_pow, hv, hs]
    unfold nativeCubic
    ring
  have hr : 0 ≤ (u * v / (Real.sqrt 3 : ℂ)).re := by
    rw [Complex.div_ofReal_re, Complex.mul_re]
    apply div_nonneg _ hsp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiff) (hy.trans hxy),
      mul_nonneg (sub_nonneg.mpr hxy) him]
  have hi : 0 ≤ (u * v / (Real.sqrt 3 : ℂ)).im := by
    rw [Complex.div_ofReal_im, Complex.mul_im]
    exact div_nonneg (add_nonneg (mul_nonneg (hy.trans hxy) him) (mul_nonneg hy hre)) hsp.le
  rw [← hw]
  exact lowerSqrt_square_upper_quadrant hr hi

lemma prefix_graph_wedge (i : Fin 4) (hi : i = 2 ∨ i = 3) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) :
    0 ≤ (prefixU i p).im ∧ (prefixU i p).im ≤ (prefixU i p).re := by
  rcases hi with rfl | rfl
  · rw [prefixU_two]
    have hp1 : p ≤ 1 := by simpa [prefixEnd] using hp.2
    norm_num [note9Point, note9Real, note9Height, note9X, note9Y, contourWeight_one,
      Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [hp.1]
  · rw [prefixU_three]
    have hp1 : p ≤ 1 / 4 := by simpa [prefixEnd] using hp.2
    norm_num [Complex.mul_re, Complex.mul_im]
    linarith

/-- The actual entire walked prefix has this signed zero-energy lift, not just its base. -/
theorem prefix_root_zero (i : Fin 4) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) :
    prefixR i 0 p = prefixU i p * zeroAux i p / (Real.sqrt 3 : ℂ) := by
  fin_cases i
  · change prefixR 0 0 p = prefixU 0 p * zeroAux 0 p / _
    rw [prefixR_zero]
    have hv := zeroAux_square 0 hp
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hw : (prefixU 0 p * zeroAux 0 p / (Real.sqrt 3 : ℂ)) ^ 2 =
        nativeCubic (prefixU 0 p) 0 := by
      rw [div_pow, mul_pow, hv, hs]
      unfold nativeCubic
      ring
    rw [← hw]
    apply lowerSqrt_square_upper_quadrant
    · simp [prefixU_zero, zeroAux_zero, Complex.mul_re, Complex.mul_im]
    · have hsp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      simp only [prefixU_zero, zeroAux_zero, Complex.div_ofReal_im]
      have hn : 0 ≤ -((-4 - 2 * p) * Real.sqrt (1 + 2 * p)) := by
        have hh := mul_nonneg (show 0 ≤ 4 + 2 * p by linarith [hp.1])
          (Real.sqrt_nonneg (1 + 2 * p))
        nlinarith
      simpa [Complex.mul_re, Complex.mul_im] using div_nonneg hn hsp.le
  · change prefixR 1 0 p = prefixU 1 p * zeroAux 1 p / _
    change -expandedArcRoot 0 1 (1 - p) = _
    have hrat : expandedRatio 0 1 (1 - p) = 1 := by
      exact div_self (expanded_cubic_ne_zero 1 (1 - p))
    rw [expandedArcRoot, hrat]
    simp only [Complex.sqrt_one, mul_one, expandedReferenceRoot,
      zeroAux_one, prefixU_one]
    ring
  · change prefixR 2 0 p = prefixU 2 p * zeroAux 2 p / _
    rw [prefixR_two, zeroAux_two]
    exact
      right_wedge_root (prefix_graph_wedge 2 (Or.inl rfl) hp).1
        (prefix_graph_wedge 2 (Or.inl rfl) hp).2
  · change prefixR 3 0 p = prefixU 3 p * zeroAux 3 p / _
    rw [prefixR_three, zeroAux_three]
    exact
      right_wedge_root (prefix_graph_wedge 3 (Or.inr rfl) hp).1
        (prefix_graph_wedge 3 (Or.inr rfl) hp).2

end WP.Analysis.PainleveLongPartial
