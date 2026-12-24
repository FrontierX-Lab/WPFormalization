import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalExteriorJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDegenerateStokesProduct
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalGaugedMatrix

/-! The lower-triangular Stokes matrices on the two outward Airy rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix ActualAiry
open PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual

/-- The original lower Stokes factor with its identity part removed. -/
def kapaevExteriorStokesResidual (s : ℂ) : Mat2 := !![0, 0; s, 0]

theorem lowerStokes_eq_one_add_exteriorResidual (s : ℂ) :
    lowerStokes s = 1 + kapaevExteriorStokesResidual s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes, kapaevExteriorStokesResidual]

/-- In the outward orientation both left Airy jumps are the same lower Stokes factor. -/
theorem normalizedAiryRJump_left :
    normalizedAiryRJump 0 = lowerStokes I ∧ normalizedAiryRJump 2 = lowerStokes I := by
  constructor <;> rfl

private lemma phaseDiagonal_lowerStokes (s g : ℂ) :
    phaseDiagonal g * lowerStokes s * phaseDiagonal (-g) =
      1 + exp (-2 * g) • kapaevExteriorStokesResidual s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, lowerStokes, kapaevExteriorStokesResidual, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.exp_neg, two_mul, Complex.exp_add, exp_ne_zero]
  ring

/-- The exact conjugation of a lower Stokes factor by the shifted spectral gauge. -/
theorem kapaevShiftedLowerStokes_conjugation {u : ℂ} (hu : u ∈ slitPlane) (g s : ℂ) :
    (branchGauge u * phaseDiagonal g) * lowerStokes s *
      (phaseDiagonal (-g) * branchGaugeInv u) =
        1 + exp (-2 * g) • (branchGauge u * kapaevExteriorStokesResidual s * branchGaugeInv u) := by
  calc
    _ = branchGauge u * (phaseDiagonal g * lowerStokes s * phaseDiagonal (-g)) *
          branchGaugeInv u := by simp only [mul_assoc]
    _ = _ := by
      rw [phaseDiagonal_lowerStokes, mul_add, add_mul, mul_one,
        (branchGauge_inverse (slitPlane_ne_zero hu)).2, Matrix.mul_smul, Matrix.smul_mul]

/-- The exact conjugated exterior Stokes jump in the bare shifted gauge. -/
theorem kapaevExteriorStokesJump_conjugation (a ε r : ℝ) (s : ℂ)
    (hu : kapaevExteriorDisplacement a ε r ∈ slitPlane) :
    let z := kapaevAiryScaledLeftRay a ε r
    let u := kapaevExteriorDisplacement a ε r
    let G := kapaevG a z
    (branchGauge u * phaseDiagonal G) * lowerStokes s *
      (phaseDiagonal (-G) * branchGaugeInv u) =
        1 + kapaevPhysicalExteriorJump a ε r 0 (kapaevExteriorStokesResidual s) := by
  intro z u G
  rw [kapaevShiftedLowerStokes_conjugation hu]
  simp only [kapaevPhysicalExteriorJump, kapaevSaddleOuterGauge, kapaevSaddleOuterGaugeInv,
    actualSaddleModel, zero_div, zero_mul, zero_smul, add_zero, sub_zero, one_mul, mul_one]
  rfl

end WP.Analysis.PainleveKapaevSaddleActual
