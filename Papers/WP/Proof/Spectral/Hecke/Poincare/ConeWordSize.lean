import Papers.WP.Proof.Spectral.Hecke.Poincare.ConeWidthComparison

/-! Uniform size estimates and multiplicativity for the actual nonnegative
Hecke word matrices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Matrix
open scoped MatrixGroups

namespace WP.V5.Spectral.HeckePoincareProof

abbrev ConeMatrix := Matrix (Fin 2) (Fin 2) ℝ

def coneRow (M : ConeMatrix) (i : Fin 2) : ℝ := M i 0 + M i 1

def coneColumn (M : ConeMatrix) (j : Fin 2) : ℝ := M 0 j + M 1 j

def coneSize (M : ConeMatrix) : ℝ := coneRow M 0 + coneRow M 1

def wordSize (w : ℝ) (ds : List HeckeDigit) : ℝ := coneSize (coneWord w ds)

def digitMagnitude (d : HeckeDigit) : ℝ := (d.2 : ℝ) + 1

def digitSizeProduct (t : ℝ) (ds : List HeckeDigit) : ℝ :=
  (ds.map (fun d => t * digitMagnitude d)).prod

theorem one_le_digitMagnitude (d : HeckeDigit) : 1 ≤ digitMagnitude d := by
  unfold digitMagnitude
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem coneSize_as_columns (M : ConeMatrix) : coneSize M = coneColumn M 0 + coneColumn M 1 := by
  simp only [coneSize,coneRow,coneColumn]
  ring

private theorem coneSize_mul (M N : ConeMatrix) :
    coneSize (M*N) = coneColumn M 0 * coneRow N 0 + coneColumn M 1 * coneRow N 1 := by
  simp only [coneSize,coneRow,coneColumn,Matrix.mul_apply,Fin.sum_univ_two]
  ring

@[simp] theorem wordSize_nil (w : ℝ) : wordSize w [] = 2 := by
  norm_num [wordSize,coneWord,coneSize,coneRow,Matrix.one_apply]

theorem coneWord_append (w : ℝ) (ds es : List HeckeDigit) :
    coneWord w (ds++es) = coneWord w ds * coneWord w es := by
  rw [coneWord,List.map_append,List.prod_append]
  rfl

private theorem coneColumn_digit_nonneg_bounds (d : HeckeDigit) (w : ℝ) (j : Fin 2) :
    digitMagnitude d * w - 1 ≤ coneColumn (coneDigit w d) j ∧
      coneColumn (coneDigit w d) j ≤ digitMagnitude d * w + 1 := by
  rcases d with ⟨ε,n⟩
  cases ε <;> fin_cases j <;> norm_num [coneColumn,coneDigit,digitMagnitude] <;>
    constructor <;> linarith

private theorem coneRow_nonneg {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) (i : Fin 2) :
    0 ≤ coneRow (coneWord w ds) i :=
  add_nonneg (coneWord_nonneg hw ds i 0) (coneWord_nonneg hw ds i 1)

private theorem coneColumn_nonneg {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) (j : Fin 2) :
    0 ≤ coneColumn (coneWord w ds) j :=
  add_nonneg (coneWord_nonneg hw ds 0 j) (coneWord_nonneg hw ds 1 j)

theorem wordSize_cons {w : ℝ} (hw : 2 ≤ w) (d : HeckeDigit) (ds : List HeckeDigit) :
    (digitMagnitude d * w - 1) * wordSize w ds ≤ wordSize w (d::ds) ∧
      wordSize w (d::ds) ≤ (digitMagnitude d * w + 1) * wordSize w ds := by
  change _ ≤ coneSize (coneDigit w d * coneWord w ds) ∧
    coneSize (coneDigit w d * coneWord w ds) ≤ _
  rw [coneSize_mul]
  constructor
  · rw [wordSize,coneSize,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (coneColumn_digit_nonneg_bounds d w 0).1 (coneRow_nonneg hw ds 0))
      (mul_le_mul_of_nonneg_right (coneColumn_digit_nonneg_bounds d w 1).1 (coneRow_nonneg hw ds 1))
  · rw [wordSize,coneSize,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (coneColumn_digit_nonneg_bounds d w 0).2 (coneRow_nonneg hw ds 0))
      (mul_le_mul_of_nonneg_right (coneColumn_digit_nonneg_bounds d w 1).2 (coneRow_nonneg hw ds 1))

theorem wordSize_nonneg {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) : 0 ≤ wordSize w ds :=
  add_nonneg (coneRow_nonneg hw ds 0) (coneRow_nonneg hw ds 1)

theorem digitSizeProduct_pos {t : ℝ} (ht : 0 < t) (ds : List HeckeDigit) :
    0 < digitSizeProduct t ds := by
  induction ds with
  | nil => simp [digitSizeProduct]
  | cons d ds ih =>
    change 0 < (t * digitMagnitude d) * digitSizeProduct t ds
    exact mul_pos (mul_pos ht (zero_lt_one.trans_le (one_le_digitMagnitude d))) ih

theorem wordSize_digit_product {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    2 * digitSizeProduct (w-1) ds ≤ wordSize w ds ∧
      wordSize w ds ≤ 2 * digitSizeProduct (w+1) ds := by
  induction ds with
  | nil => simp [digitSizeProduct]
  | cons d ds ih =>
    have hm := one_le_digitMagnitude d
    have h₁ : (w-1) * digitMagnitude d ≤ digitMagnitude d * w - 1 := by linarith
    have h₂ : digitMagnitude d * w + 1 ≤ (w+1) * digitMagnitude d := by linarith
    have h₃ : 0 ≤ (w-1) * digitMagnitude d := mul_nonneg (by linarith) (by linarith)
    have h₄ : 0 ≤ (w+1) * digitMagnitude d := mul_nonneg (by linarith) (by linarith)
    have h := wordSize_cons hw d ds
    constructor
    · calc
        2 * digitSizeProduct (w-1) (d::ds) =
            ((w-1)*digitMagnitude d) * (2*digitSizeProduct (w-1) ds) := by
          simp only [digitSizeProduct,List.map_cons,List.prod_cons]
          ring
        _ ≤ ((w-1)*digitMagnitude d) * wordSize w ds := mul_le_mul_of_nonneg_left ih.1 h₃
        _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (wordSize_nonneg hw ds)).trans h.1
    · calc
        wordSize w (d::ds) ≤ (digitMagnitude d*w+1) * wordSize w ds := h.2
        _ ≤ ((w+1)*digitMagnitude d) * wordSize w ds := mul_le_mul_of_nonneg_right h₂ (wordSize_nonneg hw ds)
        _ ≤ ((w+1)*digitMagnitude d) * (2*digitSizeProduct (w+1) ds) := mul_le_mul_of_nonneg_left ih.2 h₄
        _ = _ := by
          simp only [digitSizeProduct,List.map_cons,List.prod_cons]
          ring

theorem wordSize_pos {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) : 0 < wordSize w ds :=
  (mul_pos two_pos (digitSizeProduct_pos (by linarith) ds)).trans_le (wordSize_digit_product hw ds).1

private theorem coneDigit_all_entry_bounds (d : HeckeDigit) (w : ℝ) (i j : Fin 2) :
    (digitMagnitude d*w-2)/2 ≤ coneDigit w d i j ∧
      coneDigit w d i j ≤ (digitMagnitude d*w+2)/2 := by
  rcases d with ⟨ε,n⟩
  cases ε <;> fin_cases i <;> fin_cases j <;>
    constructor <;> norm_num [coneDigit,digitMagnitude] <;> linarith

def coneBalance (w : ℝ) : ℝ := (w-2)/(w+2)

theorem coneBalance_pos {w : ℝ} (hw : 2 < w) : 0 < coneBalance w :=
  div_pos (by linarith) (by linarith)

private theorem coneBalance_le_one {w : ℝ} (hw : 2 < w) : coneBalance w ≤ 1 :=
  (div_le_one (by linarith : 0 < w+2)).mpr (by linarith)

private theorem coneBalance_scale {w : ℝ} (hw : 2 < w) (d : HeckeDigit) (i j k : Fin 2) :
    coneBalance w * coneDigit w d i k ≤ coneDigit w d j k := by
  have hu := coneDigit_all_entry_bounds d w i k
  have hl := coneDigit_all_entry_bounds d w j k
  have h : coneBalance w * ((digitMagnitude d*w+2)/2) ≤ (digitMagnitude d*w-2)/2 := by
    rw [coneBalance,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < w+2)]
    have hm := mul_le_mul_of_nonneg_right (one_le_digitMagnitude d) (by linarith : 0 ≤ w)
    linarith
  exact (mul_le_mul_of_nonneg_left hu.2 (coneBalance_pos hw).le).trans (h.trans hl.1)

private theorem coneWord_row_balance {w : ℝ} (hw : 2 < w) (ds : List HeckeDigit) (i j : Fin 2) :
    coneBalance w * coneRow (coneWord w ds) i ≤ coneRow (coneWord w ds) j := by
  cases ds with
  | nil =>
    fin_cases i <;> fin_cases j <;>
      simpa [coneWord,coneRow,Matrix.one_apply] using coneBalance_le_one hw
  | cons d ds =>
    change coneBalance w * coneRow (coneDigit w d * coneWord w ds) i ≤
      coneRow (coneDigit w d * coneWord w ds) j
    simp only [coneRow,Matrix.mul_apply,mul_add,Finset.mul_sum,← mul_assoc]
    apply add_le_add <;>
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
        (coneBalance_scale hw d i j k) (coneWord_nonneg hw.le ds k _))

private theorem coneWord_row_ge {w : ℝ} (hw : 2 < w) (ds : List HeckeDigit) (i : Fin 2) :
    (coneBalance w / 2) * wordSize w ds ≤ coneRow (coneWord w ds) i := by
  have h₀ := coneWord_row_balance hw ds 0 i
  have h₁ := coneWord_row_balance hw ds 1 i
  unfold wordSize coneSize
  linarith

theorem wordSize_append_le {w : ℝ} (hw : 2 ≤ w) (ds es : List HeckeDigit) :
    wordSize w (ds++es) ≤ wordSize w ds * wordSize w es := by
  have hEq : wordSize w (ds++es) = coneSize (coneWord w ds * coneWord w es) := by
    rw [wordSize,coneWord_append]
  rw [hEq,coneSize_mul]
  have h₀ : coneRow (coneWord w es) 0 ≤ wordSize w es :=
    le_add_of_nonneg_right (coneRow_nonneg hw es 1)
  have h₁ : coneRow (coneWord w es) 1 ≤ wordSize w es :=
    le_add_of_nonneg_left (coneRow_nonneg hw es 0)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h₀ (coneColumn_nonneg hw ds 0))
    (mul_le_mul_of_nonneg_left h₁ (coneColumn_nonneg hw ds 1))
  nth_rw 1 [wordSize,coneSize_as_columns]
  rw [add_mul]
  exact h

theorem wordSize_append_bounds {w : ℝ} (hw : 2 < w) (ds es : List HeckeDigit) :
    (coneBalance w / 2) * (wordSize w ds * wordSize w es) ≤ wordSize w (ds++es) ∧
      wordSize w (ds++es) ≤ wordSize w ds * wordSize w es := by
  refine ⟨?_,wordSize_append_le hw.le ds es⟩
  have hEq : wordSize w (ds++es) = coneSize (coneWord w ds * coneWord w es) := by
    rw [wordSize,coneWord_append]
  rw [hEq,coneSize_mul]
  have h₀ := coneColumn_nonneg hw.le ds 0
  have h₁ := coneColumn_nonneg hw.le ds 1
  have h := add_le_add (mul_le_mul_of_nonneg_left (coneWord_row_ge hw es 0) h₀)
    (mul_le_mul_of_nonneg_left (coneWord_row_ge hw es 1) h₁)
  nth_rw 1 [wordSize,coneSize_as_columns]
  calc
    _ = coneColumn (coneWord w ds) 0 * ((coneBalance w/2) * wordSize w es) +
        coneColumn (coneWord w ds) 1 * ((coneBalance w/2) * wordSize w es) := by ring
    _ ≤ _ := h

theorem wordSize_width_comparison {w v : ℝ}
    (hw : 2 < w) (hwv : w ≤ v) (ds : List HeckeDigit) :
    ((v+2)/(w+2))^ds.length * wordSize w ds ≤ wordSize v ds ∧
      wordSize v ds ≤ ((v-2)/(w-2))^ds.length * wordSize w ds := by
  simp only [wordSize,coneSize,coneRow,mul_add]
  have h := coneWord_width_comparison hw hwv ds
  exact ⟨add_le_add (add_le_add (h 0 0).1 (h 0 1).1) (add_le_add (h 1 0).1 (h 1 1).1),
    add_le_add (add_le_add (h 0 0).2 (h 0 1).2) (add_le_add (h 1 0).2 (h 1 1).2)⟩

#print axioms wordSize_digit_product
#print axioms wordSize_append_bounds
#print axioms wordSize_width_comparison

end WP.V5.Spectral.HeckePoincareProof
