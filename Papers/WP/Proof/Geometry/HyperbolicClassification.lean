import Papers.WP.Proof.Geometry.HyperbolicAxis
import Mathlib.Analysis.SpecialFunctions.Arcosh

noncomputable section
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.Axial.Classification

/-- A concrete diagonal determinant-one matrix, used only for the elementary
linear-algebra construction below. -/
def diagonalPair (lam mu : ℝ) (hprod : lam * mu = 1) : SL(2, ℝ) :=
  ⟨!![lam, 0; 0, mu], by simpa [Matrix.det_fin_two] using hprod⟩

/-- The right-upper entry supplies explicit nonzero eigenvectors. Scaling
the first column by the inverse determinant gives a genuine SL conjugator. -/
theorem exists_conjugator_of_upper_ne_zero (A : SL(2, ℝ)) (lam mu : ℝ)
    (hprod : lam * mu = 1) (hneq : lam ≠ mu)
    (htrace : Matrix.trace A.val = lam + mu) (hb : A 0 1 ≠ 0) :
    ∃ P : SL(2, ℝ), A = P * diagonalPair lam mu hprod * P⁻¹ := by
  have ht : A 0 0 + A 1 1 = lam + mu := by simpa [Matrix.trace_fin_two] using htrace
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hl : lam ^ 2 - (A 0 0 + A 1 1) * lam + 1 = 0 := by
    rw [ht]
    nlinarith only [hprod]
  have hm : mu ^ 2 - (A 0 0 + A 1 1) * mu + 1 = 0 := by
    rw [ht]
    nlinarith only [hprod]
  let Δ : ℝ := A 0 1 * (mu - lam)
  have hΔ : Δ ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hneq.symm)
  let P : SL(2, ℝ) :=
    ⟨!![A 0 1 / Δ, A 0 1; (lam - A 0 0) / Δ, mu - A 0 0], by
      rw [Matrix.det_fin_two]
      change A 0 1 / Δ * (mu - A 0 0) - A 0 1 * ((lam - A 0 0) / Δ) = 1
      field_simp [hΔ]
      dsimp [Δ]
      ring⟩
  have hAP : A * P = P * diagonalPair lam mu hprod := by
    apply Subtype.ext
    change A.val * P.val = P.val * (diagonalPair lam mu hprod).val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, P, diagonalPair]
    · field_simp [hΔ]
      ring
    · ring
    · field_simp [hΔ]
      nlinarith only [hl, hd]
    · nlinarith only [hm, hd]
  refine ⟨P, ?_⟩
  calc
    A = A * P * P⁻¹ := by group
    _ = P * diagonalPair lam mu hprod * P⁻¹ := by rw [hAP]

/-- The determinant-one quarter-turn exchanging the two coordinate lines. -/
def quarterTurn : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

theorem quarterTurn_inv_val : quarterTurn⁻¹.val = !![(0 : ℝ), 1; -1, 0] := by
  change Matrix.adjugate !![(0 : ℝ), -1; 1, 0] = _
  norm_num [Matrix.adjugate_fin_two]

theorem quarterTurn_conjugate_val (A : SL(2, ℝ)) :
    (quarterTurn⁻¹ * A * quarterTurn).val = !![A 1 1, -A 1 0; -A 0 1, A 0 0] := by
  change quarterTurn⁻¹.val * A.val * quarterTurn.val = _
  rw [quarterTurn_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Two distinct real roots of the determinant-one characteristic polynomial
give an actual determinant-one conjugator, including triangular matrices. -/
theorem exists_conjugator_of_trace (A : SL(2, ℝ)) (lam mu : ℝ)
    (hprod : lam * mu = 1) (hneq : lam ≠ mu)
    (htrace : Matrix.trace A.val = lam + mu) :
    ∃ P : SL(2, ℝ), A = P * diagonalPair lam mu hprod * P⁻¹ := by
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have ht : A 0 0 + A 1 1 = lam + mu := by
        simpa [Matrix.trace_fin_two] using htrace
      have hd := A.property
      rw [Matrix.det_fin_two] at hd
      have hfactor : (A 0 0 - lam) * (A 0 0 - mu) = 0 := by
        nlinarith only [hd, hprod, congrArg (fun x : ℝ => x * A 0 0) ht,
          show A 0 1 * A 1 0 = 0 by rw [hb, zero_mul]]
      rcases mul_eq_zero.mp hfactor with ha | ha
      · have ha' : A 0 0 = lam := sub_eq_zero.mp ha
        have hd' : A 1 1 = mu := by linarith only [ht, ha']
        refine ⟨1, ?_⟩
        simp only [one_mul, inv_one, mul_one]
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonalPair, ha', hd', hb, hc]
      · have ha' : A 0 0 = mu := sub_eq_zero.mp ha
        have hd' : A 1 1 = lam := by linarith only [ht, ha']
        refine ⟨quarterTurn, ?_⟩
        apply Subtype.ext
        change A.val = quarterTurn.val * (diagonalPair lam mu hprod).val * quarterTurn⁻¹.val
        rw [quarterTurn_inv_val]
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [quarterTurn, diagonalPair, Matrix.mul_apply, Fin.sum_univ_two,
            ha', hd', hb, hc]
    · let B : SL(2, ℝ) := quarterTurn⁻¹ * A * quarterTurn
      have hBt : Matrix.trace B.val = lam + mu := by
        simpa only [B, inv_inv] using (trace_conjugate A quarterTurn⁻¹).trans htrace
      have hBb : B 0 1 ≠ 0 := by
        have he : B 0 1 = -A 1 0 := by
          exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1)
            (quarterTurn_conjugate_val A)
        rw [he]
        exact neg_ne_zero.mpr hc
      obtain ⟨P, hP⟩ := exists_conjugator_of_upper_ne_zero B lam mu hprod hneq hBt hBb
      refine ⟨quarterTurn * P, ?_⟩
      calc
        A = quarterTurn * B * quarterTurn⁻¹ := by dsimp [B]; group
        _ = (quarterTurn * P) * diagonalPair lam mu hprod * (quarterTurn * P)⁻¹ := by
          rw [hP]
          group
  · exact exists_conjugator_of_upper_ne_zero A lam mu hprod hneq htrace hb

/-- The positive hyperbolic length candidate determined by the original trace.
The theorem below identifies this explicit number with actual metric displacement. -/
def traceLength (A : SL(2, ℝ)) : ℝ := 2 * Real.arcosh (|Matrix.trace A.val| / 2)

theorem traceLength_pos (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    0 < traceLength A := by
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  exact Real.arcosh_pos (by linarith)

theorem cosh_traceLength (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    2 * Real.cosh (traceLength A / 2) = |Matrix.trace A.val| := by
  unfold traceLength
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.cosh_arcosh (by linarith : 1 ≤ |Matrix.trace A.val| / 2)]
  ring

theorem traceLength_neg (A : SL(2, ℝ)) : traceLength (-A) = traceLength A := by
  change 2 * Real.arcosh (|Matrix.trace (-A.val)| / 2) = _
  rw [Matrix.trace_neg, abs_neg]
  rfl

/-- Positive trace gives an actual SL conjugacy to the exponential standard
form. The real eigenvalues and all required eigenvectors are proved above. -/
theorem normal_form_of_trace_pos (A : SL(2, ℝ)) (hA : 2 < Matrix.trace A.val) :
    ∃ P : SL(2, ℝ), A = P * diagonal (traceLength A) * P⁻¹ := by
  have hAbs : |Matrix.trace A.val| = Matrix.trace A.val := abs_of_pos (by linarith)
  have hLA := traceLength_pos A (by rwa [hAbs])
  let lam : ℝ := Real.exp (traceLength A / 2)
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by linarith)
  have hlam0 : lam ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlam)
  have hprod : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
  have hneq : lam ≠ lam⁻¹ := by
    intro heq
    rw [← heq] at hprod
    nlinarith
  have ht : Matrix.trace A.val = lam + lam⁻¹ := by
    have h := cosh_traceLength A (by rwa [hAbs])
    rw [Real.cosh_eq, Real.exp_neg, hAbs] at h
    dsimp [lam]
    linarith
  obtain ⟨P, hP⟩ := exists_conjugator_of_trace A lam lam⁻¹ hprod hneq ht
  have hdiag : diagonalPair lam lam⁻¹ hprod = diagonal (traceLength A) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonalPair, diagonal, Matrix.SpecialLinearGroup.diag2,
        Matrix.SpecialLinearGroup.diag2n, Matrix.diagonal_apply, lam]
  exact ⟨P, hdiag ▸ hP⟩

/-- Every real determinant-one hyperbolic matrix has the claimed actual
positive-length normal form, up to its ineffective central sign. -/
theorem normal_form (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    ∃ P : SL(2, ℝ),
      A = P * diagonal (traceLength A) * P⁻¹ ∨
      A = -(P * diagonal (traceLength A) * P⁻¹) := by
  by_cases ht : 0 ≤ Matrix.trace A.val
  · obtain ⟨P, hP⟩ := normal_form_of_trace_pos A (by rwa [abs_of_nonneg ht] at hA)
    exact ⟨P, Or.inl hP⟩
  · have hneg : 2 < Matrix.trace (-A).val := by
      change 2 < Matrix.trace (-A.val)
      rw [Matrix.trace_neg]
      rwa [abs_of_neg (lt_of_not_ge ht)] at hA
    obtain ⟨P, hP⟩ := normal_form_of_trace_pos (-A) hneg
    refine ⟨P, Or.inr ?_⟩
    simpa only [neg_neg, traceLength_neg] using congrArg Neg.neg hP

/-- The number determined from the original trace is the infimum of actual
Poincaré displacements, not just a separately assigned algebraic length. -/
theorem translationLength_eq_traceLength (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    translationLength A = traceLength A := by
  obtain ⟨P, hP | hP⟩ := normal_form A hA
  · calc
      translationLength A = translationLength (P * diagonal (traceLength A) * P⁻¹) :=
        congrArg translationLength hP
      _ = traceLength A := by
        rw [translationLength_conjugate_diagonal, abs_of_pos (traceLength_pos A hA)]
  · calc
      translationLength A = translationLength (-(P * diagonal (traceLength A) * P⁻¹)) :=
        congrArg translationLength hP
      _ = traceLength A := by
        rw [translationLength_neg, translationLength_conjugate_diagonal,
          abs_of_pos (traceLength_pos A hA)]

theorem translationLength_eq_arcosh (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    translationLength A = 2 * Real.arcosh (|Matrix.trace A.val| / 2) :=
  translationLength_eq_traceLength A hA

theorem translationLength_pos (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    0 < translationLength A := by
  rw [translationLength_eq_traceLength A hA]
  exact traceLength_pos A hA

theorem abs_trace_eq_cosh_translationLength (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) :
    |Matrix.trace A.val| = 2 * Real.cosh (translationLength A / 2) := by
  rw [translationLength_eq_traceLength A hA]
  exact (cosh_traceLength A hA).symm

/-- Uniqueness concerns the positive length, not the conjugating matrix. -/
theorem existsUnique_positive_normal_form (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    ∃! L : ℝ, 0 < L ∧ ∃ P : SL(2, ℝ),
      A = P * diagonal L * P⁻¹ ∨ A = -(P * diagonal L * P⁻¹) := by
  refine ⟨traceLength A, ⟨traceLength_pos A hA, normal_form A hA⟩, ?_⟩
  rintro L ⟨hL, P, hP | hP⟩
  · have hl : translationLength A = L := by
      rw [hP, translationLength_conjugate_diagonal, abs_of_pos hL]
    exact hl.symm.trans (translationLength_eq_traceLength A hA)
  · have hl : translationLength A = L := by
      rw [hP, translationLength_neg, translationLength_conjugate_diagonal, abs_of_pos hL]
    exact hl.symm.trans (translationLength_eq_traceLength A hA)

/-- A conjugator selected from the proved matrix construction. No existence
or spectral assertion is supplied as an interface field. -/
def conjugator (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) : SL(2, ℝ) :=
  (normal_form A hA).choose

theorem conjugator_spec (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    A = conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹ ∨
    A = -(conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹) :=
  (normal_form A hA).choose_spec

/-- The actual isometric axis of an arbitrary hyperbolic SL matrix, obtained
by applying the proved concrete conjugator to the imaginary axis in ℍ. -/
def hyperbolicAxis (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) : ℝ → ℍ :=
  conjugateAxis (conjugator A hA)

theorem isometry_hyperbolicAxis (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    Isometry (hyperbolicAxis A hA) := isometry_conjugateAxis _

theorem hyperbolicAxis_translates (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (t : ℝ) :
    A • hyperbolicAxis A hA t = hyperbolicAxis A hA (t + translationLength A) := by
  rw [translationLength_eq_traceLength A hA]
  change A • conjugateAxis (conjugator A hA) t = _
  rcases conjugator_spec A hA with hP | hP
  · calc
      A • conjugateAxis (conjugator A hA) t =
          (conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹) •
            conjugateAxis (conjugator A hA) t := congrArg (· • _) hP
      _ = _ := conjugate_axis _ _ _
  · calc
      A • conjugateAxis (conjugator A hA) t =
          (-(conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹)) •
            conjugateAxis (conjugator A hA) t := congrArg (· • _) hP
      _ = _ := by rw [neg_smul]; exact conjugate_axis _ _ _

theorem translationLength_le_displacement (A : SL(2, ℝ)) (z : ℍ) :
    translationLength A ≤ dist z (A • z) := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
  · exact ⟨z, rfl⟩

/-- The metric infimum for every hyperbolic matrix is attained on its actual
axis, with the original physical-length normalization. -/
theorem hyperbolicAxis_displacement (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (t : ℝ) :
    dist (hyperbolicAxis A hA t) (A • hyperbolicAxis A hA t) = translationLength A := by
  rw [hyperbolicAxis_translates, (isometry_hyperbolicAxis A hA).dist_eq, Real.dist_eq]
  simpa using abs_of_pos (translationLength_pos A hA)

theorem hyperbolic_smul_ne (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    A • z ≠ z := by
  intro heq
  have h := translationLength_le_displacement A z
  rw [heq, dist_self] at h
  exact (not_le_of_gt (translationLength_pos A hA)) h

end WP.Geometry.HyperbolicModel.Axial.Classification
