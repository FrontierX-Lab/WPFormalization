import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.ModeOrthogonality

/-! Actual coefficients of an original circle function, rather than an
assumed coefficient family. Orthogonal projection and Bessel's bound are
proved from the literal period-one integrals. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

def actualCircleCoefficient (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ theta in (0 : ℝ)..1, conj (circleMode k theta) * f theta

def actualCircleProjection (s : Finset ℤ) (f : ℝ → ℂ) (theta : ℝ) : ℂ :=
  ∑ k ∈ s, actualCircleCoefficient f k * circleMode k theta

theorem continuous_actualCircleProjection (s : Finset ℤ) (f : ℝ → ℂ) :
    Continuous (actualCircleProjection s f) := by
  exact continuous_finsetSum s fun k _ => continuous_const.mul (continuous_circleMode k)

theorem actualCircleProjection_energy (s : Finset ℤ) (f : ℝ → ℂ) :
    (∫ theta in (0 : ℝ)..1, ‖actualCircleProjection s f theta‖ ^ 2) =
      ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2 :=
  finite_circle_modes_parseval s (actualCircleCoefficient f)

theorem actualCircleProjection_pairing (s : Finset ℤ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ theta in (0 : ℝ)..1, conj (actualCircleProjection s f theta) * f theta) =
      (∑ k ∈ s, (‖actualCircleCoefficient f k‖ ^ 2 : ℝ) : ℝ) := by
  have heq : (fun theta : ℝ => conj (actualCircleProjection s f theta) * f theta) =
      fun theta => ∑ k ∈ s, conj (actualCircleCoefficient f k) *
        (conj (circleMode k theta) * f theta) := by
    funext theta
    simp only [actualCircleProjection, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    change (∑ k ∈ s, conj (actualCircleCoefficient f k) * actualCircleCoefficient f k) = _
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  · intro k _
    exact (continuous_const.mul
      ((Complex.continuous_conj.comp (continuous_circleMode k)).mul hf)).intervalIntegrable 0 1

/-- The true L2 projection residual has exactly the original Parseval deficit.
No sign or comparison has been postulated for a free coefficient family. -/
theorem actualCircleProjection_residual (s : Finset ℤ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ theta in (0 : ℝ)..1, ‖f theta - actualCircleProjection s f theta‖ ^ 2) =
      (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) -
        ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2 := by
  let P := actualCircleProjection s f
  have hP : Continuous P := continuous_actualCircleProjection s f
  have hpoint (theta : ℝ) : ‖f theta - P theta‖ ^ 2 =
      ‖f theta‖ ^ 2 + ‖P theta‖ ^ 2 - 2 * (conj (P theta) * f theta).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hiff : IntervalIntegrable (fun theta => ‖f theta‖ ^ 2) volume 0 1 :=
    (hf.norm.pow 2).intervalIntegrable 0 1
  have hiP : IntervalIntegrable (fun theta => ‖P theta‖ ^ 2) volume 0 1 :=
    (hP.norm.pow 2).intervalIntegrable 0 1
  have hipair : IntervalIntegrable (fun theta => conj (P theta) * f theta) volume 0 1 :=
    ((Complex.continuous_conj.comp hP).mul hf).intervalIntegrable 0 1
  have hire : IntervalIntegrable (fun theta => (conj (P theta) * f theta).re) volume 0 1 :=
    (Complex.continuous_re.comp ((Complex.continuous_conj.comp hP).mul hf)).intervalIntegrable 0 1
  rw [show (fun theta => ‖f theta - P theta‖ ^ 2) =
      fun theta => ‖f theta‖ ^ 2 + ‖P theta‖ ^ 2 -
        2 * (conj (P theta) * f theta).re from funext hpoint,
    intervalIntegral.integral_sub (hiff.add hiP) (hire.const_mul _),
    intervalIntegral.integral_add hiff hiP, intervalIntegral.integral_const_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm hipair
  change (∫ theta in (0 : ℝ)..1, (conj (P theta) * f theta).re) =
    (∫ theta in (0 : ℝ)..1, conj (P theta) * f theta).re at hre
  rw [hre]
  dsimp only [P]
  rw [actualCircleProjection_energy, actualCircleProjection_pairing s f hf]
  simp only [Complex.ofReal_re]
  ring

/-- Actual finite Fourier coefficients of the SAME original circle function
are bounded by its full angular energy. -/
theorem actualCircleCoefficients_bessel (s : Finset ℤ) (f : ℝ → ℂ) (hf : Continuous f) :
    ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2 ≤
      ∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2 := by
  have hnonneg : 0 ≤ ∫ theta in (0 : ℝ)..1,
      ‖f theta - actualCircleProjection s f theta‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  rw [actualCircleProjection_residual s f hf] at hnonneg
  linarith

end WP.V5.Stage1.FermiCollar
