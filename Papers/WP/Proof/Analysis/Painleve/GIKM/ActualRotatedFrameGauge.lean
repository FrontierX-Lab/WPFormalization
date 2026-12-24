import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeRotation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalGaugedMatrix

/-! Exact rotation of entire spectral frames and their original phase normalization. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set
open PainleveInfinityActual PainleveVerticalActual PainleveSpectralActual PainleveSpectralParameter
open scoped Matrix.Norms.Elementwise

lemma kapaevPhaseSign_sq (k : ℤ) : kapaevPhaseSign k ^ 2 = 1 := by
  rw [kapaevPhaseSign, ← exp_nat_mul]
  change exp ((2 : ℂ) * _) = _
  rw [show (2 : ℂ) * ((k : ℂ) * (Real.pi : ℂ) * I) =
      (k : ℂ) * ((Real.pi : ℂ) * I + (Real.pi : ℂ) * I) by ring,
    exp_int_mul, exp_add, exp_pi_mul_I]
  norm_num

lemma kapaevEigenvectorRotation_cases (k : ℤ) :
    kapaevPhaseSign k = 1 ∧ kapaevEigenvectorRotation k = 1 ∨
      kapaevPhaseSign k = -1 ∧ kapaevEigenvectorRotation k = sigma1 := by
  rcases sq_eq_one_iff.mp (kapaevPhaseSign_sq k) with h | h
  · left
    refine ⟨h, ?_⟩
    rw [kapaevEigenvectorRotation, h]
    have hI : (!![1, 0; 0, 1] : Mat2) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hI, mul_one, infinityUnit_mul_self]
  · right
    refine ⟨h, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kapaevEigenvectorRotation, h, sigma1, infinityUnit, Matrix.mul_apply,
        Fin.sum_univ_two]
    all_goals field_simp [sqrtTwo_ne_zero]
    all_goals ring_nf
    all_goals simp only [sqrtTwo_sq]

lemma kapaevEigenvectorRotation_sq (k : ℤ) :
    kapaevEigenvectorRotation k * kapaevEigenvectorRotation k = 1 := by
  rcases kapaevEigenvectorRotation_cases k with ⟨_, h⟩ | ⟨_, h⟩
  · simp [h]
  · rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]

lemma kapaevEigenvectorRotation_phase (k : ℤ) (w : ℂ) :
    kapaevEigenvectorRotation k * phaseDiagonal (kapaevPhaseSign k * w) =
      phaseDiagonal w * kapaevEigenvectorRotation k := by
  rcases kapaevEigenvectorRotation_cases k with ⟨hs, h⟩ | ⟨hs, h⟩
  · simp [hs, h]
  · rw [hs, h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma1, phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact change of an entire frame along the spectral rotation, with the
normalization scalar determined by the original branch gauge. -/
def rotateActualEntireFrame (k : ℤ) (F : ℂ → Mat2) (lam : ℂ) : Mat2 :=
  (kapaevQuarterRotation k / kapaevRotation k) •
    (kapaevRotationFrame k * F (kapaevRotation k ^ 3 * lam) * kapaevEigenvectorRotation k)

lemma rotateActualEntireFrame_at_scaled (k : ℤ) (F : ℂ → Mat2) (z : ℂ) :
    rotateActualEntireFrame k F (kapaevRotation k ^ 2 * z) =
      (kapaevQuarterRotation k / kapaevRotation k) •
        (kapaevRotationFrame k * F z * kapaevEigenvectorRotation k) := by
  rw [rotateActualEntireFrame, ← mul_assoc, ← pow_add]
  change _ • (_ * F (kapaevRotation k ^ 5 * z) * _) = _
  rw [kapaevRotation_pow_five, one_mul]

/-- The rotated entire frame solves the original actual spectral equation. -/
theorem rotateActualEntireFrame_hasDerivAt (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {F : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA 0 z (kapaevRotation k * x) * F z) z)
    (lam : ℂ) :
    HasDerivAt (rotateActualEntireFrame k F)
      (actualLaxA k lam x * rotateActualEntireFrame k F lam) lam := by
  let η := kapaevRotation k
  let D := kapaevRotationFrame k
  let J := kapaevEigenvectorRotation k
  let c := kapaevQuarterRotation k / η
  have hlinear : HasDerivAt (fun z => η ^ 3 * z) (η ^ 3) lam := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id lam).const_mul (η ^ 3)
  have hcomp := (hF (η ^ 3 * lam)).scomp lam hlinear
  have hl := mat2_hasDerivAt_mul (hasDerivAt_const lam D) hcomp
  have hr := mat2_hasDerivAt_mul hl (hasDerivAt_const lam J)
  apply (hr.const_smul c).congr_deriv
  have hscale : η ^ 2 * (η ^ 3 * lam) = lam := by
    rw [← mul_assoc, ← pow_add]
    change η ^ 5 * lam = _
    rw [kapaevRotation_pow_five, one_mul]
  have hA := actualLaxA_rotation k (η ^ 3 * lam) x hx
  change actualLaxA k (η ^ 2 * (η ^ 3 * lam)) x * D =
    η ^ 3 • (D * actualLaxA 0 (η ^ 3 * lam) (η * x)) at hA
  rw [hscale] at hA
  change c • ((0 * F (η ^ 3 * lam) + D * (η ^ 3 •
      (actualLaxA 0 (η ^ 3 * lam) (η * x) * F (η ^ 3 * lam)))) * J +
      (D * F (η ^ 3 * lam)) * 0) =
    actualLaxA k lam x * (c • (D * F (η ^ 3 * lam) * J))
  simp only [zero_mul, zero_add, mul_zero, add_zero, Matrix.mul_smul, ← mul_assoc, hA,
    Matrix.smul_mul]

/-- Conjugation by the exact column permutation compares the original
normalized frames on the shared principal branch. -/
theorem rotateActualEntireFrame_normalization (k : ℤ) (x : ℂ) (F : ℂ → Mat2)
    {z : ℂ} (hz : z ≠ 0) (hk : kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi)
    (ha : kapaevSpectralAngle k + arg z ∈ Ioc (-Real.pi) Real.pi) :
    let lam := kapaevRotation k ^ 2 * z
    branchGaugeInv lam * rotateActualEntireFrame k F lam *
        phaseDiagonal (-infinityTheta x lam) =
      kapaevEigenvectorRotation k *
        (branchGaugeInv z * F z * phaseDiagonal (-infinityTheta (kapaevRotation k * x) z)) *
        kapaevEigenvectorRotation k := by
  let η := kapaevRotation k
  let D := kapaevRotationFrame k
  let J := kapaevEigenvectorRotation k
  let q := kapaevQuarterRotation k
  let lam := η ^ 2 * z
  let c := q / η
  let w := infinityTheta (η * x) z
  change branchGaugeInv lam * rotateActualEntireFrame k F lam *
      phaseDiagonal (-infinityTheta x lam) =
    J * (branchGaugeInv z * F z * phaseDiagonal (-w)) * J
  have hlam : lam ≠ 0 := mul_ne_zero (pow_ne_zero 2 (kapaevRotation_ne_zero k)) hz
  have hinv := (branchGauge_inverse hlam).1
  have hinv' := (branchGauge_inverse hz).2
  have hc : c * (η / q) = 1 := by
    dsimp only [c, q, η]
    field_simp [kapaevRotation_ne_zero k, kapaevQuarterRotation_ne_zero k]
  have hg : (c • D) * branchGauge z = branchGauge lam * J := by
    rw [Matrix.smul_mul, branchGauge_kapaevRotation k hz hk ha, smul_smul]
    change (c * (η / q)) • _ = _
    rw [hc, one_smul]
  have hg' : branchGaugeInv lam * (c • D) = J * branchGaugeInv z := by
    calc
      _ = branchGaugeInv lam * (c • D) * (branchGauge z * branchGaugeInv z) := by
        rw [hinv', mul_one]
      _ = branchGaugeInv lam * ((c • D) * branchGauge z) * branchGaugeInv z := by
        simp only [mul_assoc]
      _ = J * branchGaugeInv z := by rw [hg, ← mul_assoc _ (branchGauge lam) J, hinv, one_mul]
  have hw : -infinityTheta x lam = kapaevPhaseSign k * (-w) := by
    rw [infinityTheta_kapaevRotation k x hz hk ha]
    ring
  rw [show lam = kapaevRotation k ^ 2 * z from rfl, rotateActualEntireFrame_at_scaled]
  change branchGaugeInv lam * (c • (D * F z * J)) * phaseDiagonal (-infinityTheta x lam) = _
  rw [hw, ← Matrix.smul_mul, ← Matrix.smul_mul, ← mul_assoc (branchGaugeInv lam),
    ← mul_assoc (branchGaugeInv lam), hg']
  have hp : J * phaseDiagonal (kapaevPhaseSign k * -w) = phaseDiagonal (-w) * J :=
    kapaevEigenvectorRotation_phase k (-w)
  simp only [mul_assoc, hp]

end WP.Analysis.PainleveKapaevActual
