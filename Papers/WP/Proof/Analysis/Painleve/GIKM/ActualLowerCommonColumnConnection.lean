import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerEntireMatrix

/-! True lower/right overlap, common entire column, and the actual connection matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def lowerRightFrameCoefficient (k : ℤ) (x : ℂ) : Vec2 :=
  actualLowerEntireMatrixInverse k x 0 *ᵥ actualRightCoefficient k x

lemma actualEntireRightColumn_lower_frame (k : ℤ) (x lam : ℂ) :
    actualEntireRightColumn k x lam = actualLowerEntireMatrix k x lam *ᵥ
      lowerRightFrameCoefficient k x := by
  have hC : actualLowerCoefficient k x * actualLowerEntireMatrixInverse k x 0 = 1 := by
    simpa only [actualLowerEntireMatrix_zero] using (actualLowerEntireMatrix_inverse k x 0).2
  simp only [actualEntireRightColumn, actualLowerEntireMatrix, lowerRightFrameCoefficient,
    Matrix.mulVec_mulVec, mul_assoc, hC, mul_one]

lemma actualRightColumn_lower_overlap (k : ℤ) (x : ℂ) (w : RightDomain k x)
    (hw : verticalRadius k x < -(w : ℂ).im) :
    actualRightColumn k x w = actualLowerMatrix k x ⟨w, hw⟩ *ᵥ
      ![Complex.exp (2 * (w : ℂ)) * lowerRightFrameCoefficient k x 0, lowerRightFrameCoefficient k
        x 1] := by
  have he := actualEntireRightColumn_lower_frame k x (actualPhaseInverse x w)
  rw [actualEntireRightColumn_matches, actualLowerEntireMatrix_matches k x ⟨w, hw⟩,
    actualRightSpectral, actualLowerPhaseMatrix, lowerAmbient_apply, rightAmbient_apply] at he
  have hh := congrArg (fun v : Vec2 => Complex.exp (w : ℂ) •
    ((infinityF5Inv k x (actualPhaseInverse x w) *
      branchGaugeInv (actualPhaseInverse x w)) *ᵥ v)) he
  have hpm : Complex.exp (w : ℂ) * Complex.exp (-(w : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  simp only [Matrix.mulVec_smul, smul_smul, hpm, one_smul,
    Matrix.mulVec_mulVec, ← mul_assoc, rightGF_inverse, one_mul, Matrix.one_mulVec] at hh
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, scaled_phaseDiagonal_mulVec] at hh
  exact hh

def horizontalLowerOverlapPoint (k : ℤ) (x : ℂ) (t : ℝ) : ℂ :=
  ((verticalRadius k x + 1 + max 0 t : ℝ) : ℂ) - ((verticalRadius k x + 1 : ℝ) : ℂ) * I

lemma horizontalLowerOverlapPoint_right (k : ℤ) (x : ℂ) (t : ℝ) :
    verticalRadius k x < (horizontalLowerOverlapPoint k x t).re := by
  simp only [horizontalLowerOverlapPoint, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  linarith [le_max_left (0 : ℝ) t]

lemma horizontalLowerOverlapPoint_lower (k : ℤ) (x : ℂ) (t : ℝ) :
    verticalRadius k x < -(horizontalLowerOverlapPoint k x t).im := by
  simp [horizontalLowerOverlapPoint]

lemma horizontalLowerOverlapPoint_re_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun t : ℝ => (horizontalLowerOverlapPoint k x t).re) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with t ht
  have hR := (verticalRadius_bounds k x).1
  have hM := le_max_right (0 : ℝ) t
  simp only [horizontalLowerOverlapPoint, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  linarith

lemma horizontalLowerOverlapPoint_norm_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (fun t : ℝ => ‖horizontalLowerOverlapPoint k x t‖) atTop atTop := by
  exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (abs_re_le_norm _))
    (horizontalLowerOverlapPoint_re_tendsto k x)

/-- Actual constant coefficients are selected by the genuine horizontal overlap limits. -/
lemma lowerRightFrameCoefficient_eq_rayUnit (k : ℤ) (x : ℂ) : lowerRightFrameCoefficient k x =
  rayUnit := by
  let q := lowerRightFrameCoefficient k x
  let v (t : ℝ) : LowerDomain k x :=
    ⟨horizontalLowerOverlapPoint k x t, horizontalLowerOverlapPoint_lower k x t⟩
  let r (t : ℝ) : RightDomain k x :=
    ⟨horizontalLowerOverlapPoint k x t, horizontalLowerOverlapPoint_right k x t⟩
  let W (t : ℝ) := actualLowerMatrix k x (v t)
  let H (t : ℝ) := actualRightColumn k x (r t)
  let e (t : ℝ) := Complex.exp (-2 * horizontalLowerOverlapPoint k x t)
  have hW : Tendsto W atTop (𝓝 (1 : Mat2)) :=
    (actualLowerMatrix_tendsto k x).comp
      (tendsto_comap_iff.mpr (horizontalLowerOverlapPoint_norm_tendsto k x))
  have hH : Tendsto H atTop (𝓝 rayUnit) :=
    (actualRightColumn_tendsto k x).comp
      (tendsto_comap_iff.mpr (horizontalLowerOverlapPoint_norm_tendsto k x))
  have he : Tendsto e atTop (𝓝 0) :=
    exp_negative_double_tendsto (horizontalLowerOverlapPoint_re_tendsto k x)
  have hWentry (i j : Fin 2) : Tendsto (fun t => W t i j) atTop (𝓝 ((1 : Mat2) i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp hW)
  have hHentry (i : Fin 2) : Tendsto (fun t => H t i) atTop (𝓝 (rayUnit i)) :=
    ((continuous_apply i).tendsto _).comp hH
  have hEq (t : ℝ) : H t = W t *ᵥ
      ![Complex.exp (2 * horizontalLowerOverlapPoint k x t) * q 0, q 1] :=
    actualRightColumn_lower_overlap k x (r t) (horizontalLowerOverlapPoint_lower k x t)
  have hEq0 (t : ℝ) : e t * H t 0 = W t 0 0 * q 0 + e t * W t 0 1 * q 1 := by
    have hh := congrArg (fun z : Vec2 => z 0) (hEq t)
    have hInv : e t * Complex.exp (2 * horizontalLowerOverlapPoint k x t) = 1 := by
      dsimp [e]
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    have hh0 : H t 0 = W t 0 0 * (Complex.exp (2 * horizontalLowerOverlapPoint k x t) * q 0) +
        W t 0 1 * q 1 := by simpa [dotProduct, Fin.sum_univ_two] using hh
    rw [hh0]
    calc
      _ = (e t * Complex.exp (2 * horizontalLowerOverlapPoint k x t)) * W t 0 0 * q 0 +
        e t * W t 0 1 * q 1 := by ring
      _ = _ := by rw [hInv, one_mul]
  have hL : Tendsto (fun t => e t * H t 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul (hHentry 0)
  have hR : Tendsto (fun t => W t 0 0 * q 0 + e t * W t 0 1 * q 1) atTop (𝓝 (q 0)) := by
    simpa only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      one_mul, zero_mul, add_zero] using
      ((hWentry 0 0).mul_const (q 0)).add ((he.mul (hWentry 0 1)).mul_const (q 1))
  have hq0 : q 0 = 0 := tendsto_nhds_unique hR (hL.congr (fun t => hEq0 t))
  have hEq1 (t : ℝ) : H t 1 = W t 1 1 * q 1 := by
    have hh := congrArg (fun z : Vec2 => z 1) (hEq t)
    simpa [dotProduct, Fin.sum_univ_two, hq0] using hh
  have hq1 : q 1 = 1 := by
    have hR1 : Tendsto (fun t => W t 1 1 * q 1) atTop (𝓝 (q 1)) := by
      simpa only [Matrix.one_apply_eq, one_mul] using (hWentry 1 1).mul_const (q 1)
    have hL1 : Tendsto (fun t => W t 1 1 * q 1) atTop (𝓝 (1 : ℂ)) := by
      simpa only [rayUnit, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (hHentry 1).congr (fun t => hEq1 t)
    exact tendsto_nhds_unique hR1 hL1
  ext i
  fin_cases i
  · exact hq0
  · exact hq1

/-- The independently constructed right-domain column is the SAME entire-frame second column. -/
theorem actualEntireRightColumn_eq_lower_frame (k : ℤ) (x lam : ℂ) :
    actualEntireRightColumn k x lam = actualLowerEntireMatrix k x lam *ᵥ rayUnit := by
  rw [actualEntireRightColumn_lower_frame, lowerRightFrameCoefficient_eq_rayUnit]

/-- The original ray column is shared literally, on the entire spectral plane. -/
theorem actual_lower_ray_common_column (k : ℤ) (x lam : ℂ) :
    actualEntireRayColumn k x lam = actualLowerEntireMatrix k x lam *ᵥ rayUnit := by
  rw [actual_common_entire_recessive_column, ← actualEntireRightColumn_eq_frame,
    actualEntireRightColumn_eq_lower_frame]

lemma actual_lower_upper_common_second_column (k : ℤ) (x lam : ℂ) :
    actualLowerEntireMatrix k x lam *ᵥ rayUnit = actualEntireMatrix k x lam *ᵥ rayUnit := by
  rw [← actualEntireRightColumn_eq_lower_frame, actualEntireRightColumn_eq_frame]

/-- Actual coefficient transition, proved valid for every spectral lambda. -/
def actualLowerConnection (k : ℤ) (x : ℂ) : Mat2 :=
  actualEntireMatrixInverse k x 0 * actualLowerEntireMatrix k x 0

lemma actualLowerConnection_matches (k : ℤ) (x lam : ℂ) :
    actualLowerEntireMatrix k x lam = actualEntireMatrix k x lam * actualLowerConnection k x := by
  have hC : actualVerticalCoefficient k x * actualEntireMatrixInverse k x 0 = 1 := by
    simpa only [actualEntireMatrix_zero] using (actualEntireMatrix_inverse k x 0).2
  rw [actualLowerConnection, actualLowerEntireMatrix_zero, actualLowerEntireMatrix,
    actualEntireMatrix, mul_assoc, ← mul_assoc (actualVerticalCoefficient k x)
      (actualEntireMatrixInverse k x 0), hC, one_mul]

lemma actualLowerConnection_det (k : ℤ) (x : ℂ) : Matrix.det (actualLowerConnection k x) = 1 := by
  have hi := congrArg Matrix.det (actualEntireMatrix_inverse k x 0).1
  rw [Matrix.det_mul, actualEntireMatrix_det, Matrix.det_one] at hi
  rw [actualLowerConnection, Matrix.det_mul, actualLowerEntireMatrix_det]
  exact hi

lemma actualLowerConnection_unit (k : ℤ) (x : ℂ) : actualLowerConnection k x *ᵥ rayUnit = rayUnit
  := by
  rw [actualLowerConnection, ← Matrix.mulVec_mulVec, actual_lower_upper_common_second_column,
    Matrix.mulVec_mulVec, (actualEntireMatrix_inverse k x 0).1, Matrix.one_mulVec]

def actualLowerConnectionEntry (k : ℤ) (x : ℂ) : ℂ := actualLowerConnection k x 1 0

/-- True lower-unipotent form, after common-column identification and both determinant proofs. -/
theorem actualLowerConnection_unipotent (k : ℤ) (x : ℂ) :
    actualLowerConnection k x = !![1, 0; actualLowerConnectionEntry k x, 1] := by
  have hu := actualLowerConnection_unit k x
  have h0 := congrArg (fun v : Vec2 => v 0) hu
  have h1 := congrArg (fun v : Vec2 => v 1) hu
  have h01 : actualLowerConnection k x 0 1 = 0 := by
    simpa [rayUnit, dotProduct, Fin.sum_univ_two] using h0
  have h11 : actualLowerConnection k x 1 1 = 1 := by
    simpa [rayUnit, dotProduct, Fin.sum_univ_two] using h1
  have hd := actualLowerConnection_det k x
  rw [Matrix.det_fin_two, h01, h11, mul_one, zero_mul, sub_zero] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · exact hd
  · exact h01
  · rfl
  · exact h11

/-- All-lambda actual transition, with one shared original recessive column and genuine det one. -/
theorem actual_adjacent_upper_lower_connection (k : ℤ) (x : ℂ) :
    (∀ lam : ℂ, actualLowerEntireMatrix k x lam =
      actualEntireMatrix k x lam * actualLowerConnection k x) ∧
    (∀ lam : ℂ, actualEntireRayColumn k x lam =
      actualLowerEntireMatrix k x lam *ᵥ rayUnit) ∧
    actualLowerConnection k x *ᵥ rayUnit = rayUnit ∧
    Matrix.det (actualLowerConnection k x) = 1 ∧
    actualLowerConnection k x = !![1, 0; actualLowerConnectionEntry k x, 1] :=
  ⟨actualLowerConnection_matches k x, actual_lower_ray_common_column k x,
    actualLowerConnection_unit k x, actualLowerConnection_det k x,
    actualLowerConnection_unipotent k x⟩

/-- The actual lower normalized entire A-basis, without any flatness or canonical-sector field. -/
theorem actual_lower_normalized_entire_frame (k : ℤ) (x : ℂ) :
    AnalyticOnNhd ℂ (actualLowerEntireMatrix k x) univ ∧
    (∀ lam : ℂ, HasDerivAt (actualLowerEntireMatrix k x)
      (actualLaxA k lam x * actualLowerEntireMatrix k x lam) lam ∧
      Matrix.det (actualLowerEntireMatrix k x lam) = -1 ∧
      actualLowerEntireMatrixInverse k x lam * actualLowerEntireMatrix k x lam = 1 ∧
      actualLowerEntireMatrix k x lam * actualLowerEntireMatrixInverse k x lam = 1) ∧
    (∀ w : LowerDomain k x,
      actualLowerEntireMatrix k x (actualPhaseInverse x w) = actualLowerPhaseMatrix k x w ∧
      normalizedLowerEntireMatrix k x w = actualLowerMatrix k x w ∧
      ‖normalizedLowerEntireMatrix k x w - 1‖ ≤ 24 * phaseResidualBound k x *
        ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ)) := by
  refine ⟨actualLowerEntireMatrix_entire k x, fun lam =>
    ⟨actualLowerEntireMatrix_hasDerivAt k x lam, actualLowerEntireMatrix_det k x lam,
      (actualLowerEntireMatrix_inverse k x lam).1, (actualLowerEntireMatrix_inverse k x lam).2⟩,
    fun w => ⟨actualLowerEntireMatrix_matches k x w, normalizedLowerEntireMatrix_eq k x w, ?_⟩⟩
  rw [normalizedLowerEntireMatrix_eq]
  exact actualLowerMatrix_tail_bound k x w

end WP.Analysis.PainleveLowerActual
