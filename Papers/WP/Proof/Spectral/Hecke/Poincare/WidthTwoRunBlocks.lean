import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoIntervals

/-! Acceleration across each endpoint's consecutive unit-digit run.
Every exit block acts on the same actual projective interval. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Matrix

namespace WP.V5.Spectral.HeckePoincareProof

abbrev NonunitDigit := {d : HeckeDigit // 0 < d.2}

abbrev ExitDigit (b : Bool) := {d : HeckeDigit // d ≠ (b,0)}

abbrev CuspRunBlock := NonunitDigit ⊕ (Σ b : Bool, ℕ × ExitDigit b)

abbrev BlockLevel (n : ℕ) := {bs : List CuspRunBlock // bs.length=n}

def runBlockDigits : CuspRunBlock → List HeckeDigit
  | .inl d => [d.val]
  | .inr ⟨b,n,d⟩ => List.replicate (n+1) (b,0) ++ [d.val]

theorem runBlockDigits_nonempty (b : CuspRunBlock) : runBlockDigits b ≠ [] := by
  rcases b with d|⟨b,n,d⟩ <;> simp [runBlockDigits]

theorem coneWord_replicate (w : ℝ) (d : HeckeDigit) (n : ℕ) :
    coneWord w (List.replicate n d) = (coneDigit w d)^n := by
  simp [coneWord,List.map_replicate,List.prod_replicate]

theorem coneWord_singleton (w : ℝ) (d : HeckeDigit) : coneWord w [d] = coneDigit w d := by
  simp [coneWord]

theorem neutral_positive_pow (n : ℕ) :
    (coneDigit 2 (true,0))^n = !![1,2*(n:ℝ);0,1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coneDigit,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem neutral_negative_pow (n : ℕ) :
    (coneDigit 2 (false,0))^n = !![1,0;2*(n:ℝ),1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coneDigit,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem neutral_pow_positive_map (b : Bool) (n : ℕ) :
    PositiveConeMap ((coneDigit 2 (b,0))^n) := by
  rw [← coneWord_replicate]
  exact coneWord_positive_map (le_refl (2:ℝ)) _

theorem neutral_columns_product (b : Bool) (n : ℕ) :
    coneColumn ((coneDigit 2 (b,0))^n) 0 * coneColumn ((coneDigit 2 (b,0))^n) 1 =
      2*(n:ℝ)+1 := by
  cases b
  · rw [neutral_negative_pow]
    norm_num [coneColumn,add_comm]
  · rw [neutral_positive_pow]
    norm_num [coneColumn,add_comm]

private def balanced (M : ConeMatrix) : Prop :=
  ∀ i, M i 0 ≤ 3*M i 1 ∧ M i 1 ≤ 3*M i 0

private theorem balanced_mul_right {M N : ConeMatrix} (hM : ∀ i j, 0 ≤ M i j) (hN : balanced N) :
    balanced (M*N) := by
  intro i
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · calc
      _ ≤ M i 0 * (3*N 0 1) + M i 1 * (3*N 1 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (hN 0).1 (hM i 0))
          (mul_le_mul_of_nonneg_left (hN 1).1 (hM i 1))
      _ = _ := by ring
  · calc
      _ ≤ M i 0 * (3*N 0 0) + M i 1 * (3*N 1 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (hN 0).2 (hM i 0))
          (mul_le_mul_of_nonneg_left (hN 1).2 (hM i 1))
      _ = _ := by ring

private theorem nonunit_digit_quality {d : HeckeDigit} (hd : 0 < d.2) :
    balanced (coneDigit 2 d) ∧ ∀ j, 3 ≤ coneColumn (coneDigit 2 d) j := by
  rcases d with ⟨b,n⟩
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hd)
  constructor
  · intro i
    cases b <;> fin_cases i <;> constructor <;> norm_num [coneDigit] <;> linarith
  · intro j
    cases b <;> fin_cases j <;> norm_num [coneColumn,coneDigit] <;> linarith

private theorem opposite_neutral_quality (b : Bool) :
    balanced (coneDigit 2 (b,0) * coneDigit 2 (!b,0)) ∧
      ∀ j, 3 ≤ coneColumn (coneDigit 2 (b,0) * coneDigit 2 (!b,0)) j := by
  constructor
  · intro i
    cases b <;> fin_cases i <;> norm_num [coneDigit,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  · intro j
    cases b <;> fin_cases j <;>
      norm_num [coneDigit,coneColumn,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem runBlock_column_quality (b : CuspRunBlock) :
    balanced (coneWord 2 (runBlockDigits b)) ∧
      ∀ j, 3 ≤ coneColumn (coneWord 2 (runBlockDigits b)) j := by
  rcases b with d|⟨b,n,d⟩
  · simpa only [runBlockDigits,coneWord_singleton] using nonunit_digit_quality d.property
  · rw [runBlockDigits,coneWord_append,coneWord_singleton,coneWord_replicate]
    by_cases hd : 0 < d.val.2
    · refine ⟨balanced_mul_right (neutral_pow_positive_map b (n+1)).nonneg (nonunit_digit_quality hd).1,?_⟩
      intro j
      have h := coneColumn_mul_ge (neutral_pow_positive_map b (n+1)).column_ge_one
        (coneDigit_nonneg (le_refl (2:ℝ)) d.val) j
      rw [one_mul] at h
      exact ((nonunit_digit_quality hd).2 j).trans h
    · have hd₀ : d.val.2 = 0 := by omega
      have hd' : d.val = (!b,0) := by
        rcases d with ⟨⟨e,k⟩,h⟩
        dsimp only at hd₀
        subst k
        cases b <;> cases e <;> first | rfl | exact (h rfl).elim
      rw [hd',pow_succ,mul_assoc]
      have hPair := (coneDigit_positive_map (le_refl (2:ℝ)) (b,0)).mul
        (coneDigit_positive_map (le_refl (2:ℝ)) (!b,0))
      refine ⟨balanced_mul_right (neutral_pow_positive_map b n).nonneg (opposite_neutral_quality b).1,?_⟩
      intro j
      have h := coneColumn_mul_ge (neutral_pow_positive_map b n).column_ge_one hPair.nonneg j
      rw [one_mul] at h
      exact ((opposite_neutral_quality b).2 j).trans h

def flattenBlocks (bs : List CuspRunBlock) : List HeckeDigit := bs.flatMap runBlockDigits

@[simp] theorem flattenBlocks_nil : flattenBlocks [] = [] := rfl

@[simp] theorem flattenBlocks_cons (b : CuspRunBlock) (bs : List CuspRunBlock) :
    flattenBlocks (b::bs) = runBlockDigits b ++ flattenBlocks bs := rfl

theorem flattenBlocks_append (bs cs : List CuspRunBlock) :
    flattenBlocks (bs++cs) = flattenBlocks bs ++ flattenBlocks cs := by
  simp [flattenBlocks,List.flatMap_append]

theorem blockWord_columns_ge (bs : List CuspRunBlock) (j : Fin 2) :
    3^bs.length ≤ coneColumn (coneWord 2 (flattenBlocks bs)) j := by
  induction bs with
  | nil =>
    change (3:ℝ)^0 ≤ coneColumn (1:ConeMatrix) j
    fin_cases j <;> norm_num [coneColumn,Matrix.one_apply]
  | cons b bs ih =>
    rw [List.length_cons,pow_succ',flattenBlocks_cons,coneWord_append]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
      (coneColumn_mul_ge (runBlock_column_quality b).2 (coneWord_nonneg (le_refl (2:ℝ)) _) j)

private theorem nonempty_blockWord_balanced (bs : List CuspRunBlock) (hbs : bs ≠ []) :
    balanced (coneWord 2 (flattenBlocks bs)) := by
  induction bs with
  | nil => exact (hbs rfl).elim
  | cons b bs ih =>
    rw [flattenBlocks_cons,coneWord_append]
    cases bs with
    | nil => simpa [coneWord] using (runBlock_column_quality b).1
    | cons c cs => exact balanced_mul_right (coneWord_nonneg (le_refl (2:ℝ)) _) (ih (by simp))

theorem nonempty_blockWord_column_ratio (bs : List CuspRunBlock) (hbs : bs ≠ []) :
    let M := coneWord 2 (flattenBlocks bs)
    coneColumn M 0 ≤ 3*coneColumn M 1 ∧ coneColumn M 1 ≤ 3*coneColumn M 0 := by
  let M := coneWord 2 (flattenBlocks bs)
  have h := nonempty_blockWord_balanced bs hbs
  change coneColumn M 0 ≤ 3*coneColumn M 1 ∧ coneColumn M 1 ≤ 3*coneColumn M 0
  have h₀ : M 0 0 ≤ 3*M 0 1 ∧ M 0 1 ≤ 3*M 0 0 := h 0
  have h₁ : M 1 0 ≤ 3*M 1 1 ∧ M 1 1 ≤ 3*M 1 0 := h 1
  unfold coneColumn
  constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]

#print axioms runBlock_column_quality
#print axioms blockWord_columns_ge
#print axioms nonempty_blockWord_column_ratio

end WP.V5.Spectral.HeckePoincareProof
