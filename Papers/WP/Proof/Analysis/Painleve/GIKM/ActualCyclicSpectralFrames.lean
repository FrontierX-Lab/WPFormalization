import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLiftedSpectralAngle
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeNormalization

/-! Rotating the actual indexed frames back to one fixed Painlevé solution
gives the actual entire spectral frames at successive angular positions. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set
open PainleveInfinityActual PainleveVerticalActual PainleveLowerActual
open PainleveSpectralActual PainleveSpectralParameter
open scoped Matrix.Norms.Elementwise

lemma kapaevRotation_neg (j : ℤ) : kapaevRotation (-j) = (kapaevRotation j)⁻¹ := by
  rw [kapaevRotation, kapaevRotation, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma kapaevRotation_mul_neg (j : ℤ) : kapaevRotation j * kapaevRotation (-j) = 1 := by
  rw [kapaevRotation_neg, mul_inv_cancel₀ (kapaevRotation_ne_zero j)]

lemma kapaevRotationFrame_mul_neg (j : ℤ) :
    kapaevRotationFrame j * kapaevRotationFrame (-j) = 1 := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [kapaevRotationFrame, Matrix.mul_apply, Fin.sum_univ_two, kapaevRotation_mul_neg]

lemma kapaevRotationFrame_neg_mul (j : ℤ) :
    kapaevRotationFrame (-j) * kapaevRotationFrame j = 1 := by
  simpa only [neg_neg] using kapaevRotationFrame_mul_neg (-j)

lemma kapaevRotation_neg_pow_three (j : ℤ) :
    kapaevRotation (-j) ^ 3 = kapaevRotation j ^ 2 := by
  have h5 := kapaevRotation_pow_five j
  rw [kapaevRotation_neg, inv_pow]
  calc
    _ = (kapaevRotation j ^ 3)⁻¹ * (kapaevRotation j ^ 3 * kapaevRotation j ^ 2) := by
      rw [← pow_add, show (3 : ℕ) + 2 = 5 from rfl, h5, mul_one]
    _ = _ := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 (kapaevRotation_ne_zero j)), one_mul]

lemma actualKapaevRegularSet_inverse_rotation {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (j : ℤ) : kapaevRotation (-j) * x ∈ actualKapaevRegularSet j := by
  apply (actualKapaevRegularSet_rotation_iff j _).mpr
  rwa [← mul_assoc, kapaevRotation_mul_neg, one_mul]

/-- The inverse transport of the original Lax pair moves frames on a
rotated family member back to the same index-zero member. -/
lemma actualLaxA_inverse_rotation (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (lam : ℂ) :
    actualLaxA 0 lam x * kapaevRotationFrame (-j) =
      kapaevRotation j ^ 2 • (kapaevRotationFrame (-j) *
        actualLaxA j (kapaevRotation j ^ 2 * lam) (kapaevRotation (-j) * x)) := by
  let η := kapaevRotation j
  let D := kapaevRotationFrame j
  let Di := kapaevRotationFrame (-j)
  let xj := kapaevRotation (-j) * x
  let Aj := actualLaxA j (η ^ 2 * lam) xj
  let A₀ := actualLaxA 0 lam x
  have h := actualLaxA_rotation j lam xj (actualKapaevRegularSet_inverse_rotation hx j)
  have hxj : η * xj = x := by
    change kapaevRotation j * (kapaevRotation (-j) * x) = x
    rw [← mul_assoc, kapaevRotation_mul_neg, one_mul]
  change Aj * D = η ^ 3 • (D * actualLaxA 0 lam (η * xj)) at h
  rw [hxj] at h
  have h23 : η ^ 2 * η ^ 3 = 1 := by rw [← pow_add]; exact kapaevRotation_pow_five j
  have hLeft : Di * D = 1 := kapaevRotationFrame_neg_mul j
  have hRight : D * Di = 1 := kapaevRotationFrame_mul_neg j
  change A₀ * Di = η ^ 2 • (Di * Aj)
  calc
    _ = η ^ 2 • (η ^ 3 • (Di * D * A₀ * Di)) := by
      rw [smul_smul, h23, one_smul, hLeft, one_mul]
    _ = η ^ 2 • (Di * (η ^ 3 • (D * A₀)) * Di) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    _ = _ := by rw [← h, mul_assoc Di (Aj * D) Di, mul_assoc Aj D Di, hRight, mul_one]

/-- Both original normalized frame choices transported to the same
regular member, indexed by the actual fifth-root rotation. -/
def actualCyclicUpperFrame (j : ℤ) (x : ℂ) : ℂ → Mat2 :=
  rotateActualEntireFrame (-j) (actualEntireMatrix j (kapaevRotation (-j) * x))

def actualCyclicLowerFrame (j : ℤ) (x : ℂ) : ℂ → Mat2 :=
  rotateActualEntireFrame (-j) (actualLowerEntireMatrix j (kapaevRotation (-j) * x))

lemma originalFrame_inverse_rotation_hasDerivAt (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {F : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA j z (kapaevRotation (-j) * x) * F z) z)
    (lam : ℂ) :
    HasDerivAt (rotateActualEntireFrame (-j) F)
      (actualLaxA 0 lam x * rotateActualEntireFrame (-j) F lam) lam := by
  let η := kapaevRotation j
  let Di := kapaevRotationFrame (-j)
  let J := kapaevEigenvectorRotation (-j)
  let c := kapaevQuarterRotation (-j) / kapaevRotation (-j)
  let xj := kapaevRotation (-j) * x
  have hscale : kapaevRotation (-j) ^ 3 = η ^ 2 := kapaevRotation_neg_pow_three j
  have hfun : rotateActualEntireFrame (-j) F =
      fun z => c • (Di * F (η ^ 2 * z) * J) := by
    funext z
    unfold rotateActualEntireFrame
    rw [hscale]
  rw [hfun]
  have hlinear : HasDerivAt (fun z => η ^ 2 * z) (η ^ 2) lam := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id lam).const_mul (η ^ 2)
  have hcomp := (hF (η ^ 2 * lam)).scomp lam hlinear
  have hleft := mat2_hasDerivAt_mul (hasDerivAt_const lam Di) hcomp
  have hright := mat2_hasDerivAt_mul hleft (hasDerivAt_const lam J)
  apply (hright.const_smul c).congr_deriv
  have hA : actualLaxA 0 lam x * Di = η ^ 2 • (Di * actualLaxA j (η ^ 2 * lam) xj) :=
    actualLaxA_inverse_rotation j hx lam
  change c • ((0 * F (η ^ 2 * lam) + Di * (η ^ 2 •
      (actualLaxA j (η ^ 2 * lam) xj * F (η ^ 2 * lam)))) * J +
      (Di * F (η ^ 2 * lam)) * 0) =
    actualLaxA 0 lam x * (c • (Di * F (η ^ 2 * lam) * J))
  simp only [zero_mul, zero_add, mul_zero, add_zero, Matrix.mul_smul, ← mul_assoc, hA,
    Matrix.smul_mul]

theorem actualCyclicUpperFrame_hasDerivAt (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (lam : ℂ) :
    HasDerivAt (actualCyclicUpperFrame j x) (actualLaxA 0 lam x * actualCyclicUpperFrame j x lam) lam :=
  originalFrame_inverse_rotation_hasDerivAt j hx (actualEntireMatrix_hasDerivAt j _) lam

theorem actualCyclicLowerFrame_hasDerivAt (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (lam : ℂ) :
    HasDerivAt (actualCyclicLowerFrame j x) (actualLaxA 0 lam x * actualCyclicLowerFrame j x lam) lam :=
  originalFrame_inverse_rotation_hasDerivAt j hx (actualLowerEntireMatrix_hasDerivAt j _) lam

lemma kapaevEigenvectorRotation_det (k : ℤ) :
    Matrix.det (kapaevEigenvectorRotation k) = kapaevPhaseSign k := by
  rcases kapaevEigenvectorRotation_cases k with ⟨h, hJ⟩ | ⟨h, hJ⟩
  · simp [h, hJ]
  · simp [h, hJ, sigma1, Matrix.det_fin_two]

/-- Normalized rotations preserve the original determinant, including the
normalization scalar forced by the fourth root. -/
theorem rotateActualEntireFrame_det (k : ℤ) (F : ℂ → Mat2) (lam : ℂ) :
    Matrix.det (rotateActualEntireFrame k F lam) =
      Matrix.det (F (kapaevRotation k ^ 3 * lam)) := by
  rw [rotateActualEntireFrame, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_mul, kapaevRotationFrame_det, kapaevEigenvectorRotation_det]
  change (kapaevQuarterRotation k / kapaevRotation k) ^ 2 *
    (kapaevRotation k * (F (kapaevRotation k ^ 3 * lam)).det * kapaevPhaseSign k) =
      (F (kapaevRotation k ^ 3 * lam)).det
  rw [div_pow, kapaevQuarterRotation_sq]
  have h : kapaevPhaseSign k ^ 2 = 1 := kapaevPhaseSign_sq k
  field_simp [kapaevRotation_ne_zero k]
  linear_combination (F (kapaevRotation k ^ 3 * lam)).det * h

theorem actualCyclicFrames_det (j : ℤ) (x lam : ℂ) :
    Matrix.det (actualCyclicUpperFrame j x lam) = -1 ∧
      Matrix.det (actualCyclicLowerFrame j x lam) = -1 := by
  simp only [actualCyclicUpperFrame, actualCyclicLowerFrame, rotateActualEntireFrame_det,
    actualEntireMatrix_det, actualLowerEntireMatrix_det, and_self]

/-- Any entire solution of the original spectral equation is determined by
its actual value at the origin and the same Picard-normalized matrix. -/
theorem actualSpectralSolution_eq_from_initial (k : ℤ) (x : ℂ) {F : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA k z x * F z) z) (lam : ℂ) :
    F lam = actualSpectralPsi k x lam * F 0 := by
  let E : ℂ → Mat2 := fun z => F z - actualSpectralPsi k x z * F 0
  have he (z : ℂ) : HasDerivAt E (actualLaxA k z x * E z) z := by
    have hψ := mat2_hasDerivAt_mul (actualSpectralPsi_hasDerivAt k x z) (hasDerivAt_const z (F 0))
    apply ((hF z).sub hψ).congr_deriv
    simp only [E, mul_zero, add_zero, mul_sub, mul_assoc]
  have h0 : E 0 = 0 := by simp [E, actualSpectralPsi_zero]
  exact sub_eq_zero.mp (actualSpectral_zero_initial_unique k x he h0 lam)

/-- The constant right connection between two actual determinant-minus-one
entire solutions is computed in the same reference fiber. -/
theorem actualSpectralSolution_connection_from_initial (k : ℤ) (x : ℂ)
    {F G : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA k z x * F z) z)
    (hG : ∀ z : ℂ, HasDerivAt G (actualLaxA k z x * G z) z)
    (hd : Matrix.det (F 0) = -1) (lam : ℂ) :
    G lam = F lam * ((-Matrix.adjugate (F 0)) * G 0) := by
  have hInv : F 0 * (-Matrix.adjugate (F 0)) = 1 := by
    rw [mul_neg, Matrix.mul_adjugate, hd]
    simp
  rw [actualSpectralSolution_eq_from_initial k x hG lam,
    actualSpectralSolution_eq_from_initial k x hF lam, mul_assoc,
    ← mul_assoc (F 0), hInv, one_mul]

end WP.Analysis.PainleveKapaevActual
