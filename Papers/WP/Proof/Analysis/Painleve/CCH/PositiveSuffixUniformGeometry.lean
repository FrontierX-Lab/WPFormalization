import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCriticalSegmentContinuation

/-! The last three pieces of the original positive based lift. -/
noncomputable section
namespace WP.Analysis.PainlevePositiveSuffix
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveNativeNote9Graph PainleveNativeContourVariation
open PainleveNativeLowerContour PainleveNativeExpandedLower
open scoped Topology

def suffixIndex (i : Fin 3) : Fin 7 := ⟨i.val + 4, by omega⟩
def suffixCoordinate (i : Fin 3) (t : ℝ) : ℂ := positivePieceCoordinate (suffixIndex i) t
def suffixVelocity (i : Fin 3) (t : ℝ) : ℂ := positivePieceVelocity (suffixIndex i) t
def suffixReferenceRoot (i : Fin 3) (s : ℂ) (t : ℝ) : ℂ :=
  positivePieceRoot (suffixIndex i) s t

lemma suffixCoordinate_hasDerivAt (i : Fin 3) (t : ℝ) :
    HasDerivAt (suffixCoordinate i) (suffixVelocity i t) t :=
  positivePieceCoordinate_hasDerivAt (suffixIndex i) t

lemma suffixCoordinate_formula (i : Fin 3) (t : ℝ) :
    suffixCoordinate i t =
      (![(-1 - I : ℂ), (-7 + I) / 3, -3 + I / 3] i) +
        (![(-4 + 4 * I) / 3, (-2 / 3 : ℂ), -1 - I / 3] i) * (t : ℂ) := by
  fin_cases i
  · change note9Point 3 1 (1 - t) = _
    norm_num [note9Point, note9Real, note9Height, note9X, note9Y, contourWeight_one]
    ring
  · change note9Point 2 1 (1 - t) = _
    norm_num [note9Point, note9Real, note9Height, note9X, note9Y, contourWeight_one]
    ring
  · change note9Point 1 1 (1 - t) = _
    norm_num [note9Point, note9Real, note9Height, note9X, note9Y, contourWeight_one]
    ring

lemma suffixVelocity_formula (i : Fin 3) (t : ℝ) :
    suffixVelocity i t = ![(-4 + 4 * I) / 3, (-2 / 3 : ℂ), -1 - I / 3] i := by
  fin_cases i
  · change -note9PointP 3 1 = _
    norm_num [note9PointP, note9X, note9Y, contourWeight_one]
    ring
  · change -note9PointP 2 1 = _
    norm_num [note9PointP, note9X, note9Y, contourWeight_one]
  · change -note9PointP 1 1 = _
    norm_num [note9PointP, note9X, note9Y, contourWeight_one]
    ring

lemma suffixCoordinate_norm_upper (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖suffixCoordinate i t‖ ≤ 7 := by
  rw [suffixCoordinate_formula, Complex.norm_def]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  fin_cases i <;> norm_num [Complex.normSq_apply] <;>
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

lemma suffixVelocity_norm_upper (i : Fin 3) (t : ℝ) : ‖suffixVelocity i t‖ ≤ 30 := by
  rw [suffixVelocity_formula, Complex.norm_def]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  fin_cases i <;> norm_num [Complex.normSq_apply]

lemma suffix_cubic_norm_lower (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 100 : ℝ) ≤ ‖nativeCubic (suffixCoordinate i t) 0‖ := by
  have h1 : 1 ≤ ‖suffixCoordinate i t‖ := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (suffixCoordinate i t))).1
    rw [suffixCoordinate_formula] at hh ⊢
    fin_cases i <;> norm_num at hh ⊢ <;> linarith [ht.1]
  have h2 : 1 / 4 ≤ ‖suffixCoordinate i t + 3‖ := by
    have he : ‖suffixCoordinate i t + 3‖ ^ 2 =
        (suffixCoordinate i t + 3).re ^ 2 + (suffixCoordinate i t + 3).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hn := norm_nonneg (suffixCoordinate i t + 3)
    rw [suffixCoordinate_formula] at he hn ⊢
    fin_cases i <;> norm_num at he hn ⊢
    · nlinarith [sq_nonneg (t - 9 / 8),
        norm_nonneg ((-1 - I : ℂ) + (-4 + 4 * I) / 3 * (t : ℂ) + 3)]
    · nlinarith [sq_nonneg (2 - 2 * t),
        norm_nonneg (((-7 + I) / 3 : ℂ) + -(2 / 3 * (t : ℂ)) + 3)]
    · nlinarith [sq_nonneg (t - 1 / 10),
        norm_nonneg ((-3 + I / 3 : ℂ) + (-1 - I / 3) * (t : ℂ) + 3)]
  rw [prefix_cubic_factor, norm_div, norm_mul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖suffixCoordinate i t‖ - 1),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖suffixCoordinate i t‖)]

lemma suffix_reference_square (i : Fin 3) (s : ℂ) (t : ℝ) :
    suffixReferenceRoot i s t ^ 2 = nativeCubic (suffixCoordinate i t) s :=
  positivePieceRoot_square (suffixIndex i) s t

lemma suffix_reference_norm_lower (i : Fin 3) {s : ℂ} (hs : ‖s‖ ≤ 1 / 200)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 20 : ℝ) ≤ ‖suffixReferenceRoot i s t‖ := by
  have he : nativeCubic (suffixCoordinate i t) s =
      nativeCubic (suffixCoordinate i t) 0 + s := by unfold nativeCubic; ring
  have hh := norm_sub_norm_le (nativeCubic (suffixCoordinate i t) 0) (-s)
  rw [norm_neg, sub_neg_eq_add, ← he] at hh
  have hp : ‖nativeCubic (suffixCoordinate i t) s‖ = ‖suffixReferenceRoot i s t‖ ^ 2 := by
    rw [← suffix_reference_square i s t, norm_pow]
  rw [hp] at hh
  nlinarith [suffix_cubic_norm_lower i ht, norm_nonneg (suffixReferenceRoot i s t)]

lemma suffixReferenceRoot_norm_upper (i : Fin 3) {s : ℂ} (hs : ‖s‖ ≤ 1 / 200)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖suffixReferenceRoot i s t‖ ≤ 20 := by
  have hγ := suffixCoordinate_norm_upper i ht
  have hh : ‖nativeCubic (suffixCoordinate i t) s‖ ≤
      ‖suffixCoordinate i t‖ ^ 3 / 3 + ‖suffixCoordinate i t‖ ^ 2 + ‖s‖ := by
    unfold nativeCubic
    apply (norm_add_le _ _).trans
    gcongr
    calc
      _ ≤ ‖suffixCoordinate i t ^ 3 / 3‖ + ‖suffixCoordinate i t ^ 2‖ := norm_add_le _ _
      _ = _ := by rw [norm_div, norm_pow, norm_pow]; norm_num
  have hb : ‖suffixCoordinate i t‖ ^ 3 / 3 + ‖suffixCoordinate i t‖ ^ 2 + ‖s‖ ≤
      (7 : ℝ) ^ 3 / 3 + 7 ^ 2 + 1 / 200 := by gcongr
  rw [← suffix_reference_square, norm_pow] at hh
  nlinarith [norm_nonneg (suffixReferenceRoot i s t)]

lemma suffixReferenceRoot_differentiable (i : Fin 3) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (suffixReferenceRoot i s) t := by
  have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : HasDerivAt (fun q : ℝ => 1 - q) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((fullPieceRoot_time_hasDerivAt (positivePieceIndex (suffixIndex i)) hs hp).scomp
    t hd).neg).differentiableAt

lemma suffixReferenceRoot_time_continuous (i : Fin 3) {s : ℂ}
    (hs : s ∈ note9FullDomain) : Continuous (fun t : PrefixTime => suffixReferenceRoot i s t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (suffixReferenceRoot_differentiable i hs t.property).continuousAt.comp
    continuous_subtype_val.continuousAt

lemma suffixVelocity_continuous (i : Fin 3) : Continuous (suffixVelocity i) := by
  simp only [funext (suffixVelocity_formula i)]
  exact continuous_const

lemma suffix_coordinate_join_zero : suffixCoordinate 0 1 = suffixCoordinate 1 0 :=
  positivePieceCoordinate_join 4
lemma suffix_coordinate_join_one : suffixCoordinate 1 1 = suffixCoordinate 2 0 :=
  positivePieceCoordinate_join 5
lemma suffix_reference_join_zero {s : ℂ} (hs : s ∈ note9FullDomain) :
    suffixReferenceRoot 0 s 1 = suffixReferenceRoot 1 s 0 := positivePieceRoot_join 4 hs
lemma suffix_reference_join_one {s : ℂ} (hs : s ∈ note9FullDomain) :
    suffixReferenceRoot 1 s 1 = suffixReferenceRoot 2 s 0 := positivePieceRoot_join 5 hs
lemma suffix_first_coordinate : suffixCoordinate 0 0 = -1 - I := by
  norm_num [suffixCoordinate_formula]
lemma suffix_final_coordinate : suffixCoordinate 2 1 = -4 := by
  norm_num [suffixCoordinate_formula]
lemma critical_suffix_reference_join {s : ℂ} (hs : s ∈ note9FullDomain) :
    criticalReferenceRoot s 1 = suffixReferenceRoot 0 s 0 := by
  rw [criticalReferenceRoot_original]
  exact positivePieceRoot_join 3 hs

end WP.Analysis.PainlevePositiveSuffix
