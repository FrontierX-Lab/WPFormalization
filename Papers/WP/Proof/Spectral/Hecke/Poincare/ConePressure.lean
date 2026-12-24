import Papers.WP.Proof.Spectral.Hecke.Poincare.ActualConePoincare
import Papers.WP.Proof.Spectral.Hecke.Poincare.PressureCriterion
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The length-level sums of the original Poincaré code, their finite-block
convergence criterion, and joint continuity on the physical parameter range. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Set Matrix
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

private theorem digitSizeProduct_mono {t u : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (ds : List HeckeDigit) : digitSizeProduct t ds ≤ digitSizeProduct u ds := by
  induction ds with
  | nil => simp [digitSizeProduct]
  | cons d ds ih =>
    change (t * digitMagnitude d) * digitSizeProduct t ds ≤
      (u * digitMagnitude d) * digitSizeProduct u ds
    have hd := zero_le_one.trans (one_le_digitMagnitude d)
    exact mul_le_mul (mul_le_mul_of_nonneg_right htu hd) ih (digitSizeProduct_pos ht ds).le
      (mul_nonneg (ht.le.trans htu) hd)

private theorem digitSizeProduct_ge_pow {t : ℝ} (ht : 1 ≤ t) (ds : List HeckeDigit) :
    t^ds.length ≤ digitSizeProduct t ds := by
  induction ds with
  | nil => simp [digitSizeProduct]
  | cons d ds ih =>
    change t^(ds.length+1) ≤ (t * digitMagnitude d) * digitSizeProduct t ds
    rw [pow_succ']
    have ht' : 0 ≤ t := zero_le_one.trans ht
    exact mul_le_mul (le_mul_of_one_le_right ht' (one_le_digitMagnitude d)) ih
      (pow_nonneg ht' _) (mul_nonneg ht' (zero_le_one.trans (one_le_digitMagnitude d)))

theorem wordSize_ge_pow {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    (w-1)^ds.length ≤ wordSize w ds := by
  have h := digitSizeProduct_ge_pow (show 1 ≤ w-1 by linarith) ds
  have h' := (wordSize_digit_product hw ds).1
  have hp := (digitSizeProduct_pos (show 0 < w-1 by linarith) ds).le
  linarith

theorem one_le_wordSize {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) : 1 ≤ wordSize w ds :=
  (one_le_pow₀ (show 1 ≤ w-1 by linarith)).trans (wordSize_ge_pow hw ds)

private theorem conePoincareWeight_upper_product {w s : ℝ} (hw : 2 ≤ w) (hs : 0 ≤ s)
    (ds : List HeckeDigit) :
    conePoincareWeight w s ds ≤ (2:ℝ)^(-2*s) * wordProduct (scaledDigitWeight (w-1) s) ds := by
  unfold conePoincareWeight
  calc
    _ ≤ (2*digitSizeProduct (w-1) ds)^(-2*s) :=
      Real.rpow_le_rpow_of_nonpos
        (mul_pos two_pos (digitSizeProduct_pos (by linarith) ds))
        (wordSize_digit_product hw ds).1 (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ))
      (digitSizeProduct_pos (by linarith : 0 < w-1) ds).le,digitSizeProduct_rpow (by linarith : 0 < w-1)]

private theorem conePoincareWeight_lower_product {w s : ℝ} (hw : 2 ≤ w) (hs : 0 ≤ s)
    (ds : List HeckeDigit) :
    (2:ℝ)^(-2*s) * wordProduct (scaledDigitWeight (w+1) s) ds ≤ conePoincareWeight w s ds := by
  rw [← digitSizeProduct_rpow (show 0 < w+1 by linarith),
    ← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (digitSizeProduct_pos (show 0 < w+1 by linarith) ds).le]
  exact Real.rpow_le_rpow_of_nonpos (wordSize_pos hw ds) (wordSize_digit_product hw ds).2 (by linarith)

theorem conePoincare_converges_of_digit_tsum_lt_one {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s)
    (hSum : (∑' d, scaledDigitWeight (w-1) s d) < 1) : PoincareConverges w s := by
  rw [actual_poincare_iff_cone_summable hw (show 0 ≤ s by linarith)]
  have hsSum := scaledDigitWeight_summable (show 0 < w-1 by linarith) hs
  have hs₀ (d : HeckeDigit) := (scaledDigitWeight_pos (show 0 < w-1 by linarith) s d).le
  exact (((wordProduct_summable_iff hsSum hs₀).2 hSum).mul_left ((2:ℝ)^(-2*s))).of_nonneg_of_le
    (fun ds => (conePoincareWeight_pos hw s ds).le)
    (conePoincareWeight_upper_product hw (by linarith))

theorem conePoincare_not_converges_of_digit_tsum_ge_one {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s)
    (hSum : 1 ≤ (∑' d, scaledDigitWeight (w+1) s d)) : ¬ PoincareConverges w s := by
  rw [actual_poincare_iff_cone_summable hw (show 0 ≤ s by linarith)]
  intro hC
  have hsSum := scaledDigitWeight_summable (show 0 < w+1 by linarith) hs
  have hs₀ (d : HeckeDigit) := (scaledDigitWeight_pos (show 0 < w+1 by linarith) s d).le
  have hP := hC.of_nonneg_of_le
    (fun ds => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (wordProduct_nonneg hs₀ ds))
    (conePoincareWeight_lower_product hw (by linarith))
  have h := hP.mul_left (((2:ℝ)^(-2*s))⁻¹)
  simp only [← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) _).ne',
    one_mul] at h
  exact hSum.not_gt ((wordProduct_summable_iff hsSum hs₀).1 h)

theorem conePoincare_not_converges_of_digit_tsum_gt_one {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s)
    (hSum : 1 < (∑' d, scaledDigitWeight (w+1) s d)) : ¬ PoincareConverges w s :=
  conePoincare_not_converges_of_digit_tsum_ge_one hw hs hSum.le

def wordPressure (w s : ℝ) (n : ℕ) : ℝ :=
  ∑' ds : WordOfLength n, conePoincareWeight w s ds.val

theorem wordPressure_nonneg {w : ℝ} (hw : 2 ≤ w) (s : ℝ) (n : ℕ) : 0 ≤ wordPressure w s n :=
  tsum_nonneg (fun ds => (conePoincareWeight_pos hw s ds.val).le)

theorem wordPressure_zero_pos (w s : ℝ) : 0 < wordPressure w s 0 := by
  let : Unique (WordOfLength 0) := {
    default := ⟨[],rfl⟩
    uniq := fun ds => Subtype.ext (List.length_eq_zero_iff.mp ds.property) }
  have he : (default : WordOfLength 0).val = [] := rfl
  simpa [wordPressure,he,conePoincareWeight] using Real.rpow_pos_of_pos two_pos (-2*s)

theorem wordPressure_level_summable {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s) (n : ℕ) :
    Summable (fun ds : WordOfLength n => conePoincareWeight w s ds.val) := by
  have ht : 0 < w-1 := by linarith
  have h := (wordProduct_length (scaledDigitWeight_summable ht hs)
    (fun d => (scaledDigitWeight_pos ht s d).le) n).1.mul_left ((2:ℝ)^(-2*s))
  exact h.of_nonneg_of_le (fun ds => (conePoincareWeight_pos hw s ds.val).le)
    (fun ds => conePoincareWeight_upper_product hw (by linarith) ds.val)

theorem actual_poincare_iff_pressure_summable {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s) :
    PoincareConverges w s ↔ Summable (wordPressure w s) := by
  rw [actual_poincare_iff_cone_summable hw (show 0 ≤ s by linarith),
    wordByLength_summable_iff (fun ds => (conePoincareWeight_pos hw s ds).le)]
  exact ⟨fun h => h.2,fun h => ⟨wordPressure_level_summable hw hs,h⟩⟩

theorem conePoincareWeight_append_lower {w s : ℝ} (hw : 2 ≤ w) (hs : 0 ≤ s)
    (ds es : List HeckeDigit) :
    conePoincareWeight w s ds * conePoincareWeight w s es ≤ conePoincareWeight w s (ds++es) := by
  simp only [conePoincareWeight]
  rw [← Real.mul_rpow (wordSize_pos hw ds).le (wordSize_pos hw es).le]
  exact Real.rpow_le_rpow_of_nonpos (wordSize_pos hw _) (wordSize_append_le hw ds es) (by linarith)

private theorem conePoincareWeight_append_upper {w s : ℝ} (hw : 2 < w) (hs : 0 ≤ s)
    (ds es : List HeckeDigit) :
    conePoincareWeight w s (ds++es) ≤ (coneBalance w/2)^(-2*s) *
      (conePoincareWeight w s ds * conePoincareWeight w s es) := by
  have hc : 0 < coneBalance w/2 := div_pos (coneBalance_pos hw) two_pos
  simp only [conePoincareWeight]
  rw [← Real.mul_rpow (wordSize_pos hw.le ds).le (wordSize_pos hw.le es).le,
    ← Real.mul_rpow hc.le (mul_nonneg (wordSize_pos hw.le ds).le (wordSize_pos hw.le es).le)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (mul_pos (wordSize_pos hw.le ds) (wordSize_pos hw.le es)))
    (wordSize_append_bounds hw ds es).1 (by linarith)

theorem wordPressure_append_lower {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s) (m n : ℕ) :
    wordPressure w s m * wordPressure w s n ≤ wordPressure w s (m+n) := by
  simp only [wordPressure]
  rw [← (wordAppendEquiv m n).tsum_eq,← tsum_nonnegative_product
    (wordPressure_level_summable hw hs m) (wordPressure_level_summable hw hs n)
    (fun ds => (conePoincareWeight_pos hw s ds.val).le) (fun ds => (conePoincareWeight_pos hw s ds.val).le)]
  have hProd := nonnegative_summable_product
    (wordPressure_level_summable hw hs m) (wordPressure_level_summable hw hs n)
    (fun ds => (conePoincareWeight_pos hw s ds.val).le) (fun ds => (conePoincareWeight_pos hw s ds.val).le)
  exact hProd.tsum_le_tsum (fun x => conePoincareWeight_append_lower hw (by linarith) x.1.val x.2.val)
    ((wordAppendEquiv m n).summable_iff.2 (wordPressure_level_summable hw hs (m+n)))

theorem wordPressure_append_upper {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s) (m n : ℕ) :
    wordPressure w s (m+n) ≤ (coneBalance w/2)^(-2*s) * (wordPressure w s m * wordPressure w s n) := by
  simp only [wordPressure]
  rw [← (wordAppendEquiv m n).tsum_eq,← tsum_nonnegative_product
    (wordPressure_level_summable hw.le hs m) (wordPressure_level_summable hw.le hs n)
    (fun ds => (conePoincareWeight_pos hw.le s ds.val).le) (fun ds => (conePoincareWeight_pos hw.le s ds.val).le),
    ← tsum_mul_left]
  exact ((wordAppendEquiv m n).summable_iff.2 (wordPressure_level_summable hw.le hs (m+n))).tsum_le_tsum
    (fun x => conePoincareWeight_append_upper hw (by linarith) x.1.val x.2.val)
    ((nonnegative_summable_product
      (wordPressure_level_summable hw.le hs m) (wordPressure_level_summable hw.le hs n)
      (fun ds => (conePoincareWeight_pos hw.le s ds.val).le) (fun ds => (conePoincareWeight_pos hw.le s ds.val).le)).mul_left _)

theorem actualPoincare_of_small_pressure {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s) {n : ℕ} (hn : 0 < n)
    (hP : (coneBalance w/2)^(-2*s) * wordPressure w s n < 1) : PoincareConverges w s := by
  rw [actual_poincare_iff_pressure_summable hw.le hs]
  exact summable_level_of_small_block (Real.rpow_nonneg (by positivity [coneBalance_pos hw]) _)
    (wordPressure_nonneg hw.le s) (wordPressure_append_upper hw hs) hn hP

theorem not_actualPoincare_of_large_pressure {w s : ℝ} (hw : 2 ≤ w) (hs : 1/2 < s) {n : ℕ} (hn : 0 < n)
    (hP : 1 < wordPressure w s n) : ¬ PoincareConverges w s := by
  rw [actual_poincare_iff_pressure_summable hw hs]
  exact nonsummable_level_of_large_block (wordPressure_zero_pos w s) (wordPressure_append_lower hw hs) hn hP

private theorem continuous_coneDigit_entry (d : HeckeDigit) (i j : Fin 2) :
    Continuous (fun w => coneDigit w d i j) := by
  rcases d with ⟨b,n⟩
  cases b <;> fin_cases i <;> fin_cases j <;> simp [coneDigit] <;> fun_prop

theorem continuous_wordSize (ds : List HeckeDigit) : Continuous (fun w => wordSize w ds) := by
  have h (i j : Fin 2) : Continuous (fun w => coneWord w ds i j) := by
    induction ds generalizing i j with
    | nil => exact continuous_const
    | cons d ds ih =>
      change Continuous (fun w => (coneDigit w d * coneWord w ds) i j)
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ (fun k _ => (continuous_coneDigit_entry d i k).mul (ih k j))
  exact ((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))

theorem continuousOn_conePoincareWeight (s₀ : ℝ) (ds : List HeckeDigit) :
    ContinuousOn (fun p : ℝ × ℝ => conePoincareWeight p.1 p.2 ds) (Ici 2 ×ˢ Ici s₀) := by
  unfold conePoincareWeight
  exact ((continuous_wordSize ds).comp continuous_fst).continuousOn.rpow
    (continuous_const.mul continuous_snd).continuousOn
    (fun p hp => Or.inl (wordSize_pos hp.1 ds).ne')

theorem continuousOn_wordPressure {s₀ : ℝ} (hs₀ : 1/2 < s₀) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => wordPressure p.1 p.2 n) (Ici 2 ×ˢ Ici s₀) := by
  have hsS := scaledDigitWeight_summable (t := 1) (by norm_num) hs₀
  have hNat := (wordProduct_length hsS (fun d => (scaledDigitWeight_pos (t := 1) (by norm_num) s₀ d).le) n).1
  have hDom := hNat.mul_left ((2:ℝ)^(-2*s₀))
  apply continuousOn_tsum (fun ds => continuousOn_conePoincareWeight s₀ ds.val) hDom
  intro ds p hp
  have hw : 2 ≤ p.1 := hp.1
  have hs : s₀ ≤ p.2 := hp.2
  rw [Real.norm_of_nonneg (conePoincareWeight_pos hw p.2 ds.val).le]
  calc
    conePoincareWeight p.1 p.2 ds.val ≤ conePoincareWeight p.1 s₀ ds.val :=
      Real.rpow_le_rpow_of_exponent_le (one_le_wordSize hw ds.val) (by linarith)
    _ ≤ (2*digitSizeProduct 1 ds.val)^(-2*s₀) := Real.rpow_le_rpow_of_nonpos
      (mul_pos two_pos (digitSizeProduct_pos (by norm_num) ds.val))
      ((mul_le_mul_of_nonneg_left (digitSizeProduct_mono (by norm_num) (show (1:ℝ) ≤ p.1-1 by linarith) ds.val)
        two_pos.le).trans (wordSize_digit_product hw ds.val).1) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ))
      (digitSizeProduct_pos (by norm_num : 0 < (1:ℝ)) ds.val).le,
      digitSizeProduct_rpow (by norm_num : 0 < (1:ℝ))]

#print axioms actual_poincare_iff_pressure_summable
#print axioms continuousOn_wordPressure
#print axioms actualPoincare_of_small_pressure

end WP.V5.Spectral.HeckePoincareProof
