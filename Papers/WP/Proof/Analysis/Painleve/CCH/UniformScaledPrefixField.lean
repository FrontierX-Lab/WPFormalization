import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositivePrefixTransport

/-! Uniform estimates for the genuine scaled nonautonomous field on the
first three positive pieces. Initial energy may tend to zero. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveNativeLowerContour PainleveNativeNote9Graph
open PainleveNativeExpandedLower PainleveNativeContourVariation PainleveNote9FullDomain
open scoped Topology NNReal

lemma prefixCoordinate_norm_upper (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖prefixCoordinate i t‖ ≤ 7 := by
  fin_cases i
  · change ‖prefixCoordinate 0 t‖ ≤ 7
    rw [prefixCoordinate_zero]
    have he : (-4 - 2 * (t : ℂ)) = ((-4 - 2 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.1])]
    linarith [ht.2]
  · change ‖prefixCoordinate 1 t‖ ≤ 7
    rw [prefixCoordinate_one, terminal_arc_norm]
    norm_num
  · change ‖prefixCoordinate 2 t‖ ≤ 7
    rw [prefixCoordinate_two]
    have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hx := note9Real_mem (5 : Fin 6) hp
    have hx' : 1 / 3 ≤ note9Real 5 (1 - t) ∧ note9Real 5 (1 - t) ≤ 6 := by
      simpa [note9X] using hx
    have hy : 0 ≤ note9Height 5 (1 - t) ∧ note9Height 5 (1 - t) ≤ 1 / 3 := by
      norm_num [note9Height, note9Y]
      constructor <;> linarith [ht.1, ht.2]
    calc
      _ ≤ ‖(note9Real 5 (1 - t) : ℂ)‖ +
          ‖I * (contourWeight 1 : ℂ) * (note9Height 5 (1 - t) : ℂ)‖ := norm_add_le _ _
      _ = note9Real 5 (1 - t) + note9Height 5 (1 - t) := by
        rw [norm_mul, norm_mul, Complex.norm_I, contourWeight_one]
        simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ note9Real 5 (1 - t)),
          abs_of_nonneg hy.1]
      _ ≤ 7 := by linarith [hx'.2, hy.2]

lemma prefixVelocity_norm_upper (i : Fin 3) (t : ℝ) : ‖prefixVelocity i t‖ ≤ 30 := by
  fin_cases i
  · change ‖-note9PointP 0 1‖ ≤ 30
    norm_num [note9PointP, note9X, note9Y]
  · change ‖-expandedPieceP true 1 (1 - t)‖ ≤ 30
    simp only [norm_neg, expandedPieceP, ite_true, norm_mul, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, lowerArcPhase_real_norm, mul_one]
    have hr : expandedRadius 1 = 6 := by
      norm_num [expandedRadius, expandedA, expandedB, contourWeight_one]
    rw [hr, abs_of_pos (by norm_num), abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_four]
  · change ‖-note9PointP 5 1‖ ≤ 30
    rw [norm_neg]
    have he : note9PointP 5 1 = (17 / 3 : ℂ) + -(I * (1 / 3 : ℂ)) := by
      norm_num [note9PointP, note9X, note9Y, contourWeight_one]
    rw [he]
    have hh := norm_add_le (17 / 3 : ℂ) (-(I * (1 / 3 : ℂ)))
    norm_num [norm_mul] at hh
    linarith

lemma prefixReferenceRoot_norm_upper (i : Fin 3) {s : ℂ} (hs : ‖s‖ ≤ 1 / 200)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖prefixReferenceRoot i s t‖ ≤ 20 := by
  have hγ := prefixCoordinate_norm_upper i ht
  have hh : ‖nativeCubic (prefixCoordinate i t) s‖ ≤
      ‖prefixCoordinate i t‖ ^ 3 / 3 + ‖prefixCoordinate i t‖ ^ 2 + ‖s‖ := by
    unfold nativeCubic
    apply (norm_add_le _ _).trans
    gcongr
    calc
      _ ≤ ‖prefixCoordinate i t ^ 3 / 3‖ + ‖prefixCoordinate i t ^ 2‖ := norm_add_le _ _
      _ = _ := by rw [norm_div, norm_pow, norm_pow]; norm_num
  have hb : ‖prefixCoordinate i t‖ ^ 3 / 3 + ‖prefixCoordinate i t‖ ^ 2 + ‖s‖ ≤
      (7 : ℝ) ^ 3 / 3 + 7 ^ 2 + 1 / 200 := by gcongr
  rw [← prefix_reference_square, norm_pow] at hh
  nlinarith [norm_nonneg (prefixReferenceRoot i s t)]

lemma norm_pow_four_sub_le {u v : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) : ‖u ^ 4 - v ^ 4‖ ≤ 4 * b ^ 3 * ‖u - v‖ := by
  have he : u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by
    ring
  rw [he, norm_mul]
  have hs : ‖u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3‖ ≤ 4 * b ^ 3 := by
    calc
      _ ≤ ‖u ^ 3 + u ^ 2 * v + u * v ^ 2‖ + ‖v ^ 3‖ := norm_add_le _ _
      _ ≤ (‖u ^ 3 + u ^ 2 * v‖ + ‖u * v ^ 2‖) + ‖v ^ 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖u ^ 3‖ + ‖u ^ 2 * v‖) + ‖u * v ^ 2‖) + ‖v ^ 3‖ := by
        gcongr
        exact norm_add_le _ _
      _ = ‖u‖ ^ 3 + ‖u‖ ^ 2 * ‖v‖ + ‖u‖ * ‖v‖ ^ 2 + ‖v‖ ^ 3 := by
        simp only [norm_pow, norm_mul]
      _ ≤ b ^ 3 + b ^ 2 * b + b * b ^ 2 + b ^ 3 := by gcongr
      _ = 4 * b ^ 3 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg (u - v))]

lemma reciprocal_norm_difference {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u⁻¹ - v⁻¹‖ = ‖u - v‖ / (‖u‖ * ‖v‖) := by
  simpa only [dist_eq_norm] using dist_inv_inv₀ hu hv

lemma prefixNormalized_denominator (x A : ℂ) (hx : x ≠ 0) :
    x + A = x * (1 + A / x) := by field_simp

def prefixNormalizedField (γv r x : ℂ) (AB : PrefixState) : PrefixState :=
  ![γv / prefixAnchoredRoot r x (AB 1),
    γv * (-2 * prefixAnchoredRoot r x (AB 1) * (1 + AB 0 / x)⁻¹ +
      (784 / 625 : ℂ) * (x⁻¹) ^ 3 * ((1 + AB 0 / x)⁻¹) ^ 4)]

lemma prefixNormalizedField_eq (γv r x : ℂ) (hx : x ≠ 0) (AB : PrefixState) :
    prefixNormalizedField γv r x AB = prefixScaledField γv r x AB := by
  ext i
  fin_cases i
  · rfl
  · change γv * (-2 * prefixAnchoredRoot r x (AB 1) * (1 + AB 0 / x)⁻¹ +
        (784 / 625 : ℂ) * (x⁻¹) ^ 3 * ((1 + AB 0 / x)⁻¹) ^ 4) =
      γv * (-2 * prefixAnchoredRoot r x (AB 1) * x / (x + AB 0) +
        (784 / 625 : ℂ) * x / (x + AB 0) ^ 4)
    rw [prefixNormalized_denominator x (AB 0) hx]
    simp only [div_eq_mul_inv, mul_inv, mul_pow]
    field_simp

lemma prefix_normalized_inverse_norm {x A : ℂ} {R : ℝ} (hx : 0 < ‖x‖)
    (hA : ‖A‖ ≤ R) (hR : 2 * R ≤ ‖x‖) :
    (1 / 2 : ℝ) ≤ ‖1 + A / x‖ ∧ ‖(1 + A / x)⁻¹‖ ≤ 2 := by
  have hq : ‖A / x‖ ≤ 1 / 2 := by
    rw [norm_div]
    apply (div_le_iff₀ hx).mpr
    linarith
  have hh := norm_sub_norm_le (1 : ℂ) (-(A / x))
  rw [norm_one, norm_neg, sub_neg_eq_add] at hh
  have hd : (1 / 2 : ℝ) ≤ ‖1 + A / x‖ := by linarith
  refine ⟨hd, ?_⟩
  rw [norm_inv]
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hd
  norm_num at hi
  simpa only [one_div] using hi

lemma prefix_normalized_inverse_difference {x A B : ℂ} {R d : ℝ}
    (hx : 0 < ‖x‖) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) (hR : 2 * R ≤ ‖x‖)
    (hd : ‖A - B‖ ≤ d) :
    ‖(1 + A / x)⁻¹ - (1 + B / x)⁻¹‖ ≤ (4 / ‖x‖) * d := by
  have hda := (prefix_normalized_inverse_norm hx hA hR).1
  have hdb := (prefix_normalized_inverse_norm hx hB hR).1
  have hna : 1 + A / x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnb : 1 + B / x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [reciprocal_norm_difference hna hnb]
  have he : (1 + A / x) - (1 + B / x) = (A - B) / x := by ring
  rw [he, norm_div]
  have hp : (1 / 4 : ℝ) ≤ ‖1 + A / x‖ * ‖1 + B / x‖ := by
    nlinarith [mul_le_mul hda hdb (by norm_num) (norm_nonneg (1 + A / x))]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 + A / x‖ * ‖1 + B / x‖)).mpr
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hdx : ‖A - B‖ / ‖x‖ ≤ d / ‖x‖ := div_le_div_of_nonneg_right hd hx.le
  have hP : d ≤ 4 * d * (‖1 + A / x‖ * ‖1 + B / x‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hp hd0]
  have hh : d / ‖x‖ ≤ (4 / ‖x‖) * d * (‖1 + A / x‖ * ‖1 + B / x‖) := by
    convert div_le_div_of_nonneg_right hP hx.le using 1
    ring
  exact hdx.trans hh

lemma prefixNormalizedField_norm {γv r x : ℂ} (AB : PrefixState)
    (hγ : ‖γv‖ ≤ 30) (hx : 1 ≤ ‖x‖)
    (hvl : (1 / 40 : ℝ) ≤ ‖prefixAnchoredRoot r x (AB 1)‖)
    (hvu : ‖prefixAnchoredRoot r x (AB 1)‖ ≤ 40)
    (hW : ‖(1 + AB 0 / x)⁻¹‖ ≤ 2) :
    ‖prefixNormalizedField γv r x AB‖ ≤ 10000 := by
  have hvp : 0 < ‖prefixAnchoredRoot r x (AB 1)‖ := by linarith
  have hxinv : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    apply (inv_le_one₀ (by linarith : 0 < ‖x‖)).mpr hx
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  fin_cases i
  · change ‖γv / prefixAnchoredRoot r x (AB 1)‖ ≤ 10000
    rw [norm_div]
    apply (div_le_iff₀ hvp).mpr
    linarith
  · change ‖γv * (-2 * prefixAnchoredRoot r x (AB 1) * (1 + AB 0 / x)⁻¹ +
        (784 / 625 : ℂ) * x⁻¹ ^ 3 * ((1 + AB 0 / x)⁻¹) ^ 4)‖ ≤ 10000
    rw [norm_mul]
    have hh : ‖-2 * prefixAnchoredRoot r x (AB 1) * (1 + AB 0 / x)⁻¹ +
        (784 / 625 : ℂ) * x⁻¹ ^ 3 * ((1 + AB 0 / x)⁻¹) ^ 4‖ ≤ 192 := by
      calc
        _ ≤ ‖-2 * prefixAnchoredRoot r x (AB 1) * (1 + AB 0 / x)⁻¹‖ +
            ‖(784 / 625 : ℂ) * x⁻¹ ^ 3 * ((1 + AB 0 / x)⁻¹) ^ 4‖ := norm_add_le _ _
        _ = 2 * ‖prefixAnchoredRoot r x (AB 1)‖ * ‖(1 + AB 0 / x)⁻¹‖ +
            (784 / 625 : ℝ) * ‖x⁻¹‖ ^ 3 * ‖(1 + AB 0 / x)⁻¹‖ ^ 4 := by
          simp only [norm_mul, norm_pow]
          norm_num
        _ ≤ 2 * 40 * 2 + 2 * 1 ^ 3 * 2 ^ 4 := by
          have ha : (784 / 625 : ℝ) ≤ 2 := by norm_num
          gcongr
        _ = 192 := by norm_num
    nlinarith [mul_le_mul hγ hh (norm_nonneg _) (by norm_num : 0 ≤ (30 : ℝ))]

def prefixPairField (γv x V W : ℂ) : PrefixState :=
  ![γv * V⁻¹, γv * (-2 * V * W + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W ^ 4)]

lemma prefixNormalizedField_pair (γv r x : ℂ) (AB : PrefixState) :
    prefixNormalizedField γv r x AB = prefixPairField γv x
      (prefixAnchoredRoot r x (AB 1)) ((1 + AB 0 / x)⁻¹) := by
  ext i
  fin_cases i <;> simp [prefixNormalizedField, prefixPairField, div_eq_mul_inv]

lemma reciprocal_difference_bound {u v : ℂ}
    (hu : (1 / 40 : ℝ) ≤ ‖u‖) (hv : (1 / 40 : ℝ) ≤ ‖v‖) :
    ‖u⁻¹ - v⁻¹‖ ≤ 1600 * ‖u - v‖ := by
  have hup : 0 < ‖u‖ := by linarith
  have hvp : 0 < ‖v‖ := by linarith
  rw [reciprocal_norm_difference (norm_pos_iff.mp hup) (norm_pos_iff.mp hvp)]
  have hp : (1 / 1600 : ℝ) ≤ ‖u‖ * ‖v‖ := by
    nlinarith [mul_le_mul hu hv (by norm_num) (norm_nonneg u)]
  apply (div_le_iff₀ (mul_pos hup hvp)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (u - v))]

lemma prefixPairField_sub_norm {γv x V₁ V₂ W₁ W₂ : ℂ} {d : ℝ}
    (hγ : ‖γv‖ ≤ 30) (hx : 1 ≤ ‖x‖)
    (hV₁ : (1 / 40 : ℝ) ≤ ‖V₁‖) (hV₂ : (1 / 40 : ℝ) ≤ ‖V₂‖)
    (hVu : ‖V₂‖ ≤ 40) (hW₁ : ‖W₁‖ ≤ 2) (hW₂ : ‖W₂‖ ≤ 2)
    (hd : 0 ≤ d) (hVD : ‖V₁ - V₂‖ ≤ (20 / ‖x‖) * d)
    (hWD : ‖W₁ - W₂‖ ≤ (4 / ‖x‖) * d) :
    ‖prefixPairField γv x V₁ W₁ - prefixPairField γv x V₂ W₂‖ ≤
      (1000000 / ‖x‖) * d := by
  have hxp : 0 < ‖x‖ := by linarith
  have hxi : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ hxp).mpr hx
  have hp : ‖V₁ * W₁ - V₂ * W₂‖ ≤ (200 / ‖x‖) * d := by
    calc
      _ = ‖(V₁ - V₂) * W₁ + V₂ * (W₁ - W₂)‖ := by congr 1; ring
      _ ≤ ‖(V₁ - V₂) * W₁‖ + ‖V₂ * (W₁ - W₂)‖ := norm_add_le _ _
      _ = ‖V₁ - V₂‖ * ‖W₁‖ + ‖V₂‖ * ‖W₁ - W₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((20 / ‖x‖) * d) * 2 + 40 * ((4 / ‖x‖) * d) := by gcongr
      _ = (200 / ‖x‖) * d := by ring
  have hw4 : ‖W₁ ^ 4 - W₂ ^ 4‖ ≤ (128 / ‖x‖) * d := by
    calc
      _ ≤ 4 * (2 : ℝ) ^ 3 * ‖W₁ - W₂‖ := norm_pow_four_sub_le (by norm_num) hW₁ hW₂
      _ ≤ 4 * (2 : ℝ) ^ 3 * ((4 / ‖x‖) * d) := by gcongr
      _ = (128 / ‖x‖) * d := by ring
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (by norm_num) hxp.le) hd)).mpr
  intro i
  fin_cases i
  · change ‖γv * V₁⁻¹ - γv * V₂⁻¹‖ ≤ _
    calc
      _ = ‖γv * (V₁⁻¹ - V₂⁻¹)‖ := by rw [mul_sub]
      _ = ‖γv‖ * ‖V₁⁻¹ - V₂⁻¹‖ := norm_mul _ _
      _ ≤ 30 * (1600 * ‖V₁ - V₂‖) := by
        gcongr
        exact reciprocal_difference_bound hV₁ hV₂
      _ ≤ 30 * (1600 * ((20 / ‖x‖) * d)) := by gcongr
      _ ≤ (1000000 / ‖x‖) * d := by
        have hh : 30 * (1600 * ((20 / ‖x‖) * d)) = (960000 / ‖x‖) * d := by ring
        rw [hh]
        gcongr; norm_num
  · change ‖γv * (-2 * V₁ * W₁ + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W₁ ^ 4) -
        γv * (-2 * V₂ * W₂ + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W₂ ^ 4)‖ ≤ _
    have he : γv * (-2 * V₁ * W₁ + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W₁ ^ 4) -
        γv * (-2 * V₂ * W₂ + (784 / 625 : ℂ) * x⁻¹ ^ 3 * W₂ ^ 4) =
      γv * (-2 * (V₁ * W₁ - V₂ * W₂) +
        (784 / 625 : ℂ) * x⁻¹ ^ 3 * (W₁ ^ 4 - W₂ ^ 4)) := by ring
    rw [he, norm_mul]
    have hh : ‖-2 * (V₁ * W₁ - V₂ * W₂) +
        (784 / 625 : ℂ) * x⁻¹ ^ 3 * (W₁ ^ 4 - W₂ ^ 4)‖ ≤ (656 / ‖x‖) * d := by
      calc
        _ ≤ ‖-2 * (V₁ * W₁ - V₂ * W₂)‖ +
            ‖(784 / 625 : ℂ) * x⁻¹ ^ 3 * (W₁ ^ 4 - W₂ ^ 4)‖ := norm_add_le _ _
        _ = 2 * ‖V₁ * W₁ - V₂ * W₂‖ +
            (784 / 625 : ℝ) * ‖x⁻¹‖ ^ 3 * ‖W₁ ^ 4 - W₂ ^ 4‖ := by
          simp only [norm_mul, norm_pow]
          norm_num
        _ ≤ 2 * ((200 / ‖x‖) * d) + 2 * 1 ^ 3 * ((128 / ‖x‖) * d) := by
          have ha : (784 / 625 : ℝ) ≤ 2 := by norm_num
          gcongr
        _ = (656 / ‖x‖) * d := by ring
    calc
      _ ≤ 30 * ((656 / ‖x‖) * d) := mul_le_mul hγ hh (norm_nonneg _) (by norm_num)
      _ = (19680 / ‖x‖) * d := by ring
      _ ≤ (1000000 / ‖x‖) * d := by gcongr; norm_num

lemma prefixReferenceRoot_time_continuous (i : Fin 3) {s : ℂ}
    (hs : s ∈ note9FullDomain) : Continuous (fun t : PrefixTime => prefixReferenceRoot i s t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
  have ht : HasDerivAt (fun q : ℝ => 1 - q) (-1) (t : ℝ) :=
    (hasDerivAt_id (t : ℝ)).const_sub 1
  have hc := ((fullPieceRoot_time_hasDerivAt (positivePieceIndex (prefixIndex i)) hs hp).scomp
    (t : ℝ) ht).neg.continuousAt
  exact hc.comp (f := fun t : PrefixTime => (t : ℝ)) continuous_subtype_val.continuousAt

lemma prefixVelocity_continuous (i : Fin 3) : Continuous (prefixVelocity i) :=
  (fullPieceVelocity_continuous (positivePieceIndex (prefixIndex i))).neg.comp
    (continuous_const.sub continuous_id)

lemma prefix_ratio_bound {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R)
    (i : Fin 3) {s x : ℂ} (hs : ‖s‖ ≤ 1 / 200) (hx : 400 * R / η + 1 ≤ ‖x‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : ℂ} (hB : ‖B‖ ≤ R) :
    ‖B / (x * prefixReferenceRoot i s t ^ 2)‖ ≤ η := by
  have hr := prefix_reference_norm_lower i hs ht
  have hrs : (1 / 400 : ℝ) ≤ ‖prefixReferenceRoot i s t‖ ^ 2 := by nlinarith
  have hxp : 0 < ‖x‖ := by
    have hh : 0 ≤ 400 * R / η := div_nonneg (by positivity) hη.le
    linarith
  have hm : R ≤ η * ‖x‖ / 400 := by
    have hh := (div_le_iff₀ hη).mp (show 400 * R / η ≤ ‖x‖ by linarith)
    nlinarith
  have hden : ‖x‖ / 400 ≤ ‖x‖ * ‖prefixReferenceRoot i s t‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrs hxp.le]
  rw [norm_div, norm_mul, norm_pow]
  apply (div_le_iff₀ (by positivity : 0 < ‖x‖ * ‖prefixReferenceRoot i s t‖ ^ 2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden hη.le]

def uniformPrefixField (i : Fin 3) (s x : ℂ) :
    PrefixTime × PrefixStateBall 40000 → PrefixState :=
  fun p => prefixNormalizedField (prefixVelocity i p.1) (prefixReferenceRoot i s p.1) x p.2

set_option maxHeartbeats 800000 in
-- The estimates elaborate all components of the same state-dependent complex field.
theorem exists_uniform_prefix_field : ∃ T : ℝ, 0 < T ∧
    ∀ (i : Fin 3) (s x : ℂ), s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
      Continuous (uniformPrefixField i s x) ∧
      (∀ p, ‖uniformPrefixField i s x p‖ ≤ 10000) ∧
      ∀ (t : PrefixTime) (a b : PrefixStateBall 40000),
        ‖uniformPrefixField i s x (t, a) - uniformPrefixField i s x (t, b)‖ ≤
          (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖ := by
  obtain ⟨η₀, hη₀, hfactor⟩ := exists_prefix_factor_disk
  let η := min η₀ (1 / 4 : ℝ)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  let T := max (400 * 40000 / η + 1) 2000000
  refine ⟨T, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2000000) (le_max_right _ _), ?_⟩
  intro i s x hsH hs hx
  have hxQ : 400 * 40000 / η + 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxM : 2000000 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hxR : 2 * (40000 : ℝ) ≤ ‖x‖ := by linarith
  have hcoord (a : PrefixStateBall 40000) (j : Fin 2) : ‖(a : PrefixState) j‖ ≤ 40000 :=
    (norm_le_pi_norm (a : PrefixState) j).trans (by simpa only [mem_closedBall,
      dist_zero_right] using a.property)
  have hq (t : PrefixTime) (a : PrefixStateBall 40000) :
      ‖(a : PrefixState) 1 / (x * prefixReferenceRoot i s t ^ 2)‖ ≤ η :=
    prefix_ratio_bound hη (by norm_num) i hs hxQ t.property (hcoord a 1)
  have hfac (t : PrefixTime) (a : PrefixStateBall 40000) :
      (1 / 2 : ℝ) ≤ (prefixRootFactor ((a : PrefixState) 1 /
        (x * prefixReferenceRoot i s t ^ 2))).re ∧
      ‖prefixRootFactor ((a : PrefixState) 1 / (x * prefixReferenceRoot i s t ^ 2))‖ ≤ 2 :=
    hfactor _ ((hq t a).trans (min_le_left _ _))
  have hvl (t : PrefixTime) (a : PrefixStateBall 40000) : (1 / 40 : ℝ) ≤
      ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x ((a : PrefixState) 1)‖ := by
    have hh := prefixAnchoredRoot_norm_lower (hfac t a).1
    linarith [prefix_reference_norm_lower i hs t.property]
  have hvu (t : PrefixTime) (a : PrefixStateBall 40000) :
      ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x ((a : PrefixState) 1)‖ ≤ 40 := by
    rw [prefixAnchoredRoot, norm_mul]
    nlinarith [mul_le_mul (prefixReferenceRoot_norm_upper i hs t.property) (hfac t a).2
      (norm_nonneg _) (by norm_num : 0 ≤ (20 : ℝ))]
  have hw (a : PrefixStateBall 40000) : ‖(1 + (a : PrefixState) 0 / x)⁻¹‖ ≤ 2 :=
    (prefix_normalized_inverse_norm hxp (hcoord a 0) hxR).2
  have hcont : Continuous (uniformPrefixField i s x) := by
    have hr : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        prefixReferenceRoot i s p.1) :=
      (prefixReferenceRoot_time_continuous i hsH).comp continuous_fst
    have ha (j : Fin 2) : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        (p.2 : PrefixState) j) := (continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd)
    have hrn (p : PrefixTime × PrefixStateBall 40000) : prefixReferenceRoot i s p.1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
        (prefix_reference_norm_lower i hs p.1.property))
    have hratio : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        (p.2 : PrefixState) 1 / (x * prefixReferenceRoot i s p.1 ^ 2)) :=
      (ha 1).div (continuous_const.mul (hr.pow 2))
        (fun p => mul_ne_zero hx0 (pow_ne_zero 2 (hrn p)))
    have hsqrt : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        prefixRootFactor ((p.2 : PrefixState) 1 / (x * prefixReferenceRoot i s p.1 ^ 2))) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have hreal : 0 < (1 + (p.2 : PrefixState) 1 /
          (x * prefixReferenceRoot i s p.1 ^ 2)).re := by
        have hh := (abs_le.mp (Complex.abs_re_le_norm ((p.2 : PrefixState) 1 /
          (x * prefixReferenceRoot i s p.1 ^ 2)))).1
        have hcap : η ≤ 1 / 4 := min_le_right _ _
        simp only [Complex.add_re, Complex.one_re]
        linarith [hq p.1 p.2]
      exact (Complex.continuousAt_sqrt (Or.inl hreal.le)).comp
        (f := fun p : PrefixTime × PrefixStateBall 40000 => 1 + (p.2 : PrefixState) 1 /
          (x * prefixReferenceRoot i s p.1 ^ 2)) (continuous_const.add hratio).continuousAt
    have hV : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        prefixAnchoredRoot (prefixReferenceRoot i s p.1) x ((p.2 : PrefixState) 1)) := hr.mul hsqrt
    have hVn (p : PrefixTime × PrefixStateBall 40000) :
        prefixAnchoredRoot (prefixReferenceRoot i s p.1) x ((p.2 : PrefixState) 1) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hvl p.1 p.2))
    have hW : Continuous (fun p : PrefixTime × PrefixStateBall 40000 =>
        (1 + (p.2 : PrefixState) 0 / x)⁻¹) :=
      (continuous_const.add ((ha 0).div_const x)).inv₀ (fun p => norm_pos_iff.mp
        (lt_of_lt_of_le (by norm_num) (prefix_normalized_inverse_norm hxp (hcoord p.2 0) hxR).1))
    have hγ : Continuous (fun p : PrefixTime × PrefixStateBall 40000 => prefixVelocity i p.1) :=
      (prefixVelocity_continuous i).comp (continuous_subtype_val.comp continuous_fst)
    apply continuous_pi
    intro j
    fin_cases j
    · exact hγ.mul (hV.inv₀ hVn)
    · exact hγ.mul (((continuous_const.mul hV).mul hW).add
        ((continuous_const.mul continuous_const).mul (hW.pow 4)))
  refine ⟨hcont, ?_, ?_⟩
  · intro p
    exact prefixNormalizedField_norm p.2 (prefixVelocity_norm_upper i p.1)
      (by linarith) (hvl p.1 p.2) (hvu p.1 p.2) (hw p.2)
  · intro t a b
    have hdB : ‖(a : PrefixState) 1 - (b : PrefixState) 1‖ ≤
        ‖(a : PrefixState) - (b : PrefixState)‖ :=
      norm_le_pi_norm ((a : PrefixState) - (b : PrefixState)) 1
    have hdA : ‖(a : PrefixState) 0 - (b : PrefixState) 0‖ ≤
        ‖(a : PrefixState) - (b : PrefixState)‖ :=
      norm_le_pi_norm ((a : PrefixState) - (b : PrefixState)) 0
    have hr := prefix_reference_norm_lower i hs t.property
    have hrn : prefixReferenceRoot i s t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hVD : ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x ((a : PrefixState) 1) -
        prefixAnchoredRoot (prefixReferenceRoot i s t) x ((b : PrefixState) 1)‖ ≤
        (20 / ‖x‖) * ‖(a : PrefixState) - (b : PrefixState)‖ := by
      apply (prefixAnchoredRoot_lipschitz hrn hx0 (hfac t a).1 (hfac t b).1).trans
      apply (div_le_iff₀ (mul_pos hxp (norm_pos_iff.mpr hrn))).mpr
      have hp : ‖(a : PrefixState) - (b : PrefixState)‖ ≤
          20 * ‖(a : PrefixState) - (b : PrefixState)‖ * ‖prefixReferenceRoot i s t‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hr
          (norm_nonneg ((a : PrefixState) - (b : PrefixState)))]
      have he : ((20 / ‖x‖) * ‖(a : PrefixState) - (b : PrefixState)‖) *
          (‖x‖ * ‖prefixReferenceRoot i s t‖) =
          20 * ‖(a : PrefixState) - (b : PrefixState)‖ * ‖prefixReferenceRoot i s t‖ := by
        field_simp
      rw [he]
      exact hdB.trans hp
    have hWD := prefix_normalized_inverse_difference hxp (hcoord a 0) (hcoord b 0) hxR hdA
    change ‖prefixNormalizedField _ _ _ _ - prefixNormalizedField _ _ _ _‖ ≤ _
    rw [prefixNormalizedField_pair, prefixNormalizedField_pair]
    apply (prefixPairField_sub_norm (prefixVelocity_norm_upper i t) (by linarith)
      (hvl t a) (hvl t b) (hvu t b) (hw a) (hw b) (norm_nonneg _) hVD hWD).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (div_le_iff₀ hxp).mpr
    linarith

/-- All continuity, bounds and self-map hypotheses of Banach are actually
supplied by the same scaled field, uniformly as the initial energy tends to zero. -/
theorem exists_uniform_scaled_piece_flow : ∃ T : ℝ, 0 < T ∧
    ∀ (i : Fin 3) (s x : ℂ), s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
      ∀ b : PrefixState, ‖b‖ ≤ 20000 →
        ∃ (_hF : Continuous (uniformPrefixField i s x)) (f : PrefixSpace) (hf : ‖f‖ ≤ 40000),
          ‖f‖ ≤ ‖b‖ + 10000 ∧ f ⟨0, by norm_num⟩ = b ∧
          (∀ t : PrefixTime, f t = b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ),
            prefixRestrictedField (uniformPrefixField i s x) f hf u) ∧
          ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
            (uniformPrefixField i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t := by
  obtain ⟨T, hT, hdata⟩ := exists_uniform_prefix_field
  refine ⟨T, hT, ?_⟩
  intro i s x hsH hs hx b hb
  obtain ⟨hF, hbound, hLip⟩ := hdata i s x hsH hs hx
  obtain ⟨f, hf, hnorm, hzero, hint, hder⟩ := exists_prefix_piece_flow
    (uniformPrefixField i s x) hF (by norm_num) hbound hLip b (by linarith)
  exact ⟨hF, f, hf, hnorm, hzero, hint, hder⟩

end WP.Analysis.PainlevePositivePrefix
