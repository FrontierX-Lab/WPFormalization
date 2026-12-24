import Papers.WP.Proof.Intersection.FormalEvolutionUnique
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- Spatial and spectral differentiations commute. -/
theorem seriesDx_spectral_derivative (f : JetSeries) :
    seriesDx (PowerSeries.derivative f) = PowerSeries.derivative (seriesDx f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_seriesDx, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    coeff_seriesDx]
  simp [Derivation.leibniz, smul_eq_mul, mul_comm]

theorem spectral_derivative_iterate_dx (f : JetSeries) (k : ℕ) :
    PowerSeries.derivative ((seriesDx : JetSeries → JetSeries)^[k] f) =
      (seriesDx : JetSeries → JetSeries)^[k] (PowerSeries.derivative f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← seriesDx_spectral_derivative,
      ih, Function.iterate_succ_apply']

/-- Differentiating the resolvent equation in the spectral variable supplies
its variation under translation of the potential `u₀`. -/
theorem resolventLinearization_translation :
    resolventLinearization (PowerSeries.X*(resolvent+
      2*PowerSeries.X*PowerSeries.derivative resolvent)) =
      4*PowerSeries.X*resolvent^2 := by
  have h := congrArg (fun f : JetSeries => PowerSeries.derivative f) resolvent_quadratic
  have h2 : PowerSeries.derivative (2 : JetSeries) = 0 := PowerSeries.derivative.map_natCast 2
  have h4 : PowerSeries.derivative (4 : JetSeries) = 0 := PowerSeries.derivative.map_natCast 4
  have h8 : PowerSeries.derivative (8 : JetSeries) = 0 := PowerSeries.derivative.map_natCast 8
  have h2D : seriesDx (2 : JetSeries) = 0 := seriesDx.map_natCast 2
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    PowerSeries.derivative_C, PowerSeries.derivative_X, spectral_derivative_iterate_dx,
    ← seriesDx_spectral_derivative, h2, h4, h8, smul_eq_mul, mul_zero, add_zero,
    zero_add] at h
  simp only [resolventLinearization, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_add, Derivation.leibniz, seriesDx_X,
    h2D, smul_eq_mul, mul_zero, add_zero]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
  linear_combination PowerSeries.X^2*h

/-- Uniform variation under the actual evolutionary derivation with characteristic one. -/
theorem resolvent_translation :
    seriesEvolution 1 resolvent = PowerSeries.X*(resolvent+
      2*PowerSeries.X*PowerSeries.derivative resolvent) := by
  apply resolventLinearization_injective
  rw [resolventLinearization_evolution, resolventLinearization_translation, map_one, mul_one]

theorem coeff_spectralEuler (f : JetSeries) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X*PowerSeries.derivative f) =
      (n : Jet)*PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Translation in `u₀` lowers the resolvent coefficient with its exact factor. -/
theorem resolventCoefficient_translation (n : ℕ) :
    evolution 1 (resolventCoefficient (n+1)) =
      (2*(n:Jet)+1)*resolventCoefficient n := by
  have h := congrArg (PowerSeries.coeff (n+1)) resolvent_translation
  rw [coeff_seriesEvolution, coeff_resolvent, PowerSeries.coeff_succ_X_mul] at h
  simp only [map_add, mul_assoc, PowerSeries.coeff_ofNat_mul, coeff_spectralEuler,
    coeff_resolvent] at h
  rw [h]
  ring

/-- The exact normalized density-lowering identity needed for string. -/
theorem lenardDensity_translation (n : ℕ) :
    evolution 1 (lenardDensity (n+1)) = lenardDensity n := by
  simp only [lenardDensity, evolution_apply_C_mul, resolventCoefficient_translation]
  apply MvPolynomial.funext
  intro x
  have hw : (lenardScale n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lenardScale_pos n)
  have hn : 2*(n:ℚ)+1 ≠ 0 := by positivity
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, eval_C,
    lenardScale_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  field_simp

end WP.Analysis.DifferentialPolynomials
