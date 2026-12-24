import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRotatedFrameGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse

/-! The exact quarter-root gauge on the lifted angular coordinate records
the change of the original spectral normalization after a full turn. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual

/-- The quarter root continued with the real angle as its parameter. -/
def liftedSpectralQuarter (r θ : ℝ) : ℂ :=
  exp ((θ : ℂ) * I / 4) * branchQuarter (r : ℂ)

/-- The original spectral gauge carried along the lifted angle. -/
def liftedSpectralGauge (r θ : ℝ) : Mat2 :=
  !![liftedSpectralQuarter r θ, 0; 0, (liftedSpectralQuarter r θ)⁻¹] * infinityUnit

/-- The original exponential phase carried along the same lifted angle. -/
def liftedSpectralPhase (x : ℂ) (r θ : ℝ) : ℂ :=
  (4 / 5 : ℂ) * (liftedSpectralQuarter r θ ^ 2) ^ 5 + x * liftedSpectralQuarter r θ ^ 2

lemma liftedSpectralQuarter_eq_branchQuarter {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedSpectralQuarter r θ = branchQuarter (spectralConeRay r θ) := by
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have ha : θ + arg (r : ℂ) ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [arg_ofReal_of_nonneg hr.le, add_zero] using hθ
  rw [spectralConeRay, mul_comm (r : ℂ), mul_comm I, branchQuarter,
    ActualAiry.airyRotation_cpow θ hr₀ hθ ha]
  unfold liftedSpectralQuarter branchQuarter
  congr 2
  ring

lemma liftedSpectralGauge_eq_branchGauge {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedSpectralGauge r θ = branchGauge (spectralConeRay r θ) := by
  rw [liftedSpectralGauge, liftedSpectralQuarter_eq_branchQuarter hr hθ, branchGauge]

lemma liftedSpectralPhase_eq_infinityTheta (x : ℂ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    liftedSpectralPhase x r θ = infinityTheta x (spectralConeRay r θ) := by
  rw [liftedSpectralPhase, liftedSpectralQuarter_eq_branchQuarter hr hθ, branchQuarter_sq,
    infinityTheta_root_form]

lemma liftedSpectralQuarter_add_rotation (k : ℤ) (r θ : ℝ) :
    liftedSpectralQuarter r (θ + kapaevSpectralAngle k) =
      kapaevQuarterRotation k * liftedSpectralQuarter r θ := by
  unfold liftedSpectralQuarter kapaevQuarterRotation
  push_cast
  rw [show ((θ : ℂ) + (kapaevSpectralAngle k : ℂ)) * I / 4 =
      (kapaevSpectralAngle k : ℂ) * I / 4 + (θ : ℂ) * I / 4 by ring, exp_add, mul_assoc]

lemma liftedSpectralPhase_add_rotation (k : ℤ) (x : ℂ) (r θ : ℝ) :
    liftedSpectralPhase x r (θ + kapaevSpectralAngle k) =
      kapaevPhaseSign k * liftedSpectralPhase (kapaevRotation k * x) r θ := by
  rw [liftedSpectralPhase, liftedSpectralPhase, liftedSpectralQuarter_add_rotation,
    mul_pow, mul_pow, ← pow_mul]
  have hpow : (2 : ℕ) * 5 = 10 := rfl
  rw [hpow, kapaevQuarterRotation_ten, kapaevQuarterRotation_sq]
  ring

lemma liftedSpectralQuarter_full_turn (r θ : ℝ) :
    liftedSpectralQuarter r (θ + 2 * Real.pi) = I * liftedSpectralQuarter r θ := by
  unfold liftedSpectralQuarter
  push_cast
  rw [show ((θ : ℂ) + 2 * (Real.pi : ℂ)) * I / 4 =
      (Real.pi : ℂ) / 2 * I + (θ : ℂ) * I / 4 by ring,
    exp_add, exp_pi_div_two_mul_I, mul_assoc]

lemma liftedSpectralPhase_full_turn (x : ℂ) (r θ : ℝ) :
    liftedSpectralPhase x r (θ + 2 * Real.pi) = -liftedSpectralPhase x r θ := by
  rw [liftedSpectralPhase, liftedSpectralPhase, liftedSpectralQuarter_full_turn, mul_pow, I_sq]
  ring

lemma liftedSpectralGauge_full_turn (r θ : ℝ) :
    liftedSpectralGauge r (θ + 2 * Real.pi) = liftedSpectralGauge r θ * (I • sigma1) := by
  rw [liftedSpectralGauge, liftedSpectralGauge, liftedSpectralQuarter_full_turn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma1, infinityUnit, Matrix.mul_apply,
      Fin.sum_univ_two, _root_.mul_inv_rev, inv_I]
  all_goals ring

/-- One full turn changes the normalized spectral prefactor by the literal
right matrix in the original five-sector product. -/
theorem lifted_spectral_asymptotic_factor_full_turn (x : ℂ) (r θ : ℝ) :
    liftedSpectralGauge r (θ + 2 * Real.pi) *
        phaseDiagonal (liftedSpectralPhase x r (θ + 2 * Real.pi)) =
      liftedSpectralGauge r θ * phaseDiagonal (liftedSpectralPhase x r θ) * (I • sigma1) := by
  rw [liftedSpectralGauge_full_turn, liftedSpectralPhase_full_turn, mul_assoc, mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, sigma1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end WP.Analysis.PainleveKapaevActual
