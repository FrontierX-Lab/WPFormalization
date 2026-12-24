import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicSpectralFrames

/-! The same rotated entire spectral frames, evaluated on the lifted
angular coordinate without losing the phase at the branch cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise

lemma spectralConeRay_add_kapaevRotation (k : ℤ) (r θ : ℝ) :
    spectralConeRay r (θ + kapaevSpectralAngle k) =
      kapaevRotation k ^ 2 * spectralConeRay r θ := by
  rw [spectralConeRay, spectralConeRay, kapaevRotation_sq]
  push_cast
  rw [mul_add, exp_add]
  rw [mul_comm I (kapaevSpectralAngle k : ℂ)]
  ring

def liftedSpectralGaugeInv (r θ : ℝ) : Mat2 :=
  infinityUnit * !![(liftedSpectralQuarter r θ)⁻¹, 0; 0, liftedSpectralQuarter r θ]

lemma liftedSpectralGaugeInv_eq_branchGaugeInv {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedSpectralGaugeInv r θ = branchGaugeInv (spectralConeRay r θ) := by
  rw [liftedSpectralGaugeInv, liftedSpectralQuarter_eq_branchQuarter hr hθ, branchGaugeInv]

lemma liftedSpectralQuarter_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    liftedSpectralQuarter r θ ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (branchQuarter_ne_zero (ofReal_ne_zero.mpr hr.ne'))

lemma liftedSpectralGaugeInverse {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    liftedSpectralGaugeInv r θ * liftedSpectralGauge r θ = 1 ∧
      liftedSpectralGauge r θ * liftedSpectralGaugeInv r θ = 1 := by
  have h := liftedSpectralQuarter_ne_zero hr θ
  constructor
  · rw [liftedSpectralGaugeInv, liftedSpectralGauge]
    have hDiag : (!![(liftedSpectralQuarter r θ)⁻¹, 0; 0, liftedSpectralQuarter r θ] : Mat2) *
          !![liftedSpectralQuarter r θ, 0; 0, (liftedSpectralQuarter r θ)⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
    rw [mul_assoc, ← mul_assoc _ _ infinityUnit, hDiag, one_mul, infinityUnit_mul_self]
  · rw [liftedSpectralGaugeInv, liftedSpectralGauge, ← mul_assoc _ infinityUnit _,
      mul_assoc _ infinityUnit infinityUnit, infinityUnit_mul_self, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

lemma liftedSpectralGauge_add_rotation (k : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    kapaevRotationFrame k * liftedSpectralGauge r θ =
      (kapaevRotation k / kapaevQuarterRotation k) •
        (liftedSpectralGauge r (θ + kapaevSpectralAngle k) * kapaevEigenvectorRotation k) := by
  have hq := kapaevQuarterRotation_ne_zero k
  have hzq := liftedSpectralQuarter_ne_zero hr θ
  have hs := kapaevQuarterRotation_sq k
  unfold liftedSpectralGauge kapaevEigenvectorRotation
  have hgroup (Q S : Mat2) :
      (Q * infinityUnit) * (infinityUnit * S * infinityUnit) = Q * S * infinityUnit := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc Q infinityUnit infinityUnit,
      infinityUnit_mul_self, mul_one]
  rw [liftedSpectralQuarter_add_rotation, hgroup, ← smul_mul_assoc, ← mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kapaevRotationFrame, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  simpa only [mul_comm (kapaevRotation k) (kapaevPhaseSign k)] using hs

/-- The lifted normalization of a rotated frame uses the same original
angle and the original two columns, with their exact permutation. -/
theorem rotateActualEntireFrame_lifted_normalization (k : ℤ) (x : ℂ)
    (F : ℂ → Mat2) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let a := θ + kapaevSpectralAngle k
    liftedSpectralGaugeInv r a * rotateActualEntireFrame k F (spectralConeRay r a) *
        phaseDiagonal (-liftedSpectralPhase x r a) =
      kapaevEigenvectorRotation k *
        (liftedSpectralGaugeInv r θ * F (spectralConeRay r θ) *
          phaseDiagonal (-liftedSpectralPhase (kapaevRotation k * x) r θ)) *
        kapaevEigenvectorRotation k := by
  let η := kapaevRotation k
  let D := kapaevRotationFrame k
  let J := kapaevEigenvectorRotation k
  let q := kapaevQuarterRotation k
  let c := q / η
  let a := θ + kapaevSpectralAngle k
  let w := liftedSpectralPhase (η * x) r θ
  let B := liftedSpectralGauge r a
  let Bi := liftedSpectralGaugeInv r a
  let G := liftedSpectralGauge r θ
  let Gi := liftedSpectralGaugeInv r θ
  let z := spectralConeRay r θ
  change Bi * rotateActualEntireFrame k F (spectralConeRay r a) *
      phaseDiagonal (-liftedSpectralPhase x r a) = J * (Gi * F z * phaseDiagonal (-w)) * J
  have hinv : Bi * B = 1 := (liftedSpectralGaugeInverse hr a).1
  have hinv' : G * Gi = 1 := (liftedSpectralGaugeInverse hr θ).2
  have hc : c * (η / q) = 1 := by
    dsimp only [c, q, η]
    field_simp [kapaevRotation_ne_zero k, kapaevQuarterRotation_ne_zero k]
  have hg : (c • D) * G = B * J := by
    rw [Matrix.smul_mul]
    have he : D * G = (η / q) • (B * J) := liftedSpectralGauge_add_rotation k hr θ
    rw [he, smul_smul, hc, one_smul]
  have hg' : Bi * (c • D) = J * Gi := by
    calc
      _ = Bi * (c • D) * (G * Gi) := by rw [hinv', mul_one]
      _ = Bi * ((c • D) * G) * Gi := by simp only [mul_assoc]
      _ = J * Gi := by rw [hg, ← mul_assoc Bi B J, hinv, one_mul]
  have hw : -liftedSpectralPhase x r a = kapaevPhaseSign k * (-w) := by
    have he : liftedSpectralPhase x r a = kapaevPhaseSign k * w :=
      liftedSpectralPhase_add_rotation k x r θ
    rw [he]
    ring
  have hz : spectralConeRay r a = η ^ 2 * z := spectralConeRay_add_kapaevRotation k r θ
  rw [hz, rotateActualEntireFrame_at_scaled]
  change Bi * (c • (D * F z * J)) * phaseDiagonal (-liftedSpectralPhase x r a) = _
  rw [hw, ← Matrix.smul_mul, ← Matrix.smul_mul, ← mul_assoc Bi, ← mul_assoc Bi, hg']
  have hp : J * phaseDiagonal (kapaevPhaseSign k * -w) = phaseDiagonal (-w) * J :=
    kapaevEigenvectorRotation_phase k (-w)
  simp only [mul_assoc, hp]

end WP.Analysis.PainleveKapaevActual
