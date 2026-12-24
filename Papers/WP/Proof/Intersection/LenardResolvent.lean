import Papers.WP.Proof.Intersection.PowerSeriesDerivation
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Triangular algebraic construction of all coefficients of the KdV resolvent. -/
def resolventCoefficient : ℕ → Jet
  | 0 => 1
  | n + 1 => C (1/8) * (
      8 * X 0 * (∑ i : Fin (n+1), resolventCoefficient i * resolventCoefficient (n-i))
      + 2 * (∑ i : Fin (n+1), resolventCoefficient i *
          (dx : Jet → Jet)^[2] (resolventCoefficient (n-i)))
      - (∑ i : Fin (n+1), dx (resolventCoefficient i) * dx (resolventCoefficient (n-i)))
      - 4 * (∑ i : Fin n, resolventCoefficient (i+1) * resolventCoefficient (n-i)))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem resolventCoefficient_zero : resolventCoefficient 0 = 1 := by rw [resolventCoefficient]

def resolvent : JetSeries := PowerSeries.mk resolventCoefficient

@[simp] theorem coeff_resolvent (n : ℕ) :
    PowerSeries.coeff n resolvent = resolventCoefficient n := PowerSeries.coeff_mk _ _

private theorem coeff_mul_as_fin (f g : JetSeries) (n : ℕ) :
    PowerSeries.coeff n (f*g) =
      ∑ i : Fin (n+1), PowerSeries.coeff i f * PowerSeries.coeff (n-i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

private theorem square_succ (a : ℕ → Jet) (ha : a 0 = 1) (n : ℕ) :
    (∑ i : Fin (n+2), a i * a (n+1-i)) =
      2*a (n+1) + ∑ i : Fin n, a (i+1) * a (n-i) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, ha, one_mul, Fin.val_succ]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, Nat.add_sub_add_right, Nat.sub_self,
    ha, mul_one]
  ring

/-- A quadratic identity constructs the entire Lenard sequence without choosing antiderivatives. -/
theorem resolvent_quadratic :
    4*resolvent^2 = PowerSeries.C 4 + PowerSeries.X *
      (8*PowerSeries.C (X 0)*resolvent^2 +
       2*resolvent*((seriesDx : JetSeries → JetSeries)^[2] resolvent) -
       (seriesDx resolvent)^2) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [pow_two, coeff_mul_as_fin]
  | succ n =>
    simp only [mul_assoc, map_add, PowerSeries.coeff_succ_X_mul, map_sub,
      PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false, zero_add,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul, pow_two, coeff_mul_as_fin,
      coeff_resolvent, coeff_iterate_seriesDx, coeff_seriesDx]
    rw [square_succ resolventCoefficient resolventCoefficient_zero n]
    rw [resolventCoefficient.eq_2]
    apply MvPolynomial.funext
    intro x
    simp
    ring

@[simp] theorem resolvent_constantCoeff : PowerSeries.constantCoeff resolvent = 1 := by
  exact resolventCoefficient_zero

theorem resolvent_ne_zero : resolvent ≠ 0 := by
  intro h
  have hh := congrArg PowerSeries.constantCoeff h
  simp at hh

/-- The quadratic resolvent identity implies every Lenard step simultaneously. -/
theorem resolvent_differential :
    4 * seriesDx resolvent = PowerSeries.X *
      (4 * PowerSeries.C (X 1) * resolvent +
       8 * PowerSeries.C (X 0) * seriesDx resolvent +
       (seriesDx : JetSeries → JetSeries)^[3] resolvent) := by
  have h := congrArg (fun f : JetSeries => seriesDx f) resolvent_quadratic
  have hn (n : ℕ) : seriesDx (n : JetSeries) = 0 := seriesDx.map_natCast n
  have hn' (n : ℕ) : dx (n : Jet) = 0 := dx.map_natCast n
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    seriesDx_C, seriesDx_X, dx_X, smul_eq_mul] at h
  have h2 : seriesDx (2 : JetSeries) = 0 := hn 2
  have h4 : seriesDx (4 : JetSeries) = 0 := hn 4
  have h8 : seriesDx (8 : JetSeries) = 0 := hn 8
  have h4' : dx (4 : Jet) = 0 := hn' 4
  simp only [h2, h4, h8, h4', map_zero, mul_zero, add_zero, zero_add] at h
  have hh : (2*resolvent) * (4 * seriesDx resolvent - PowerSeries.X *
      (4 * PowerSeries.C (X 1) * resolvent +
       8 * PowerSeries.C (X 0) * seriesDx resolvent +
       (seriesDx : JetSeries → JetSeries)^[3] resolvent)) = 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    linear_combination h
  have htwo : (2 : JetSeries) ≠ 0 := by
    intro htwo
    have htwo' : (2 : Jet) = 0 := PowerSeries.C_injective
      (by simpa only [map_ofNat, map_zero] using htwo)
    norm_num at htwo'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero htwo resolvent_ne_zero))

/-- Uniform, all-order Lenard recursion for the constructed differential polynomials. -/
theorem resolventCoefficient_lenard (n : ℕ) :
    4 * dx (resolventCoefficient (n+1)) =
      4 * X 1 * resolventCoefficient n + 8 * X 0 * dx (resolventCoefficient n) +
      (dx : Jet → Jet)^[3] (resolventCoefficient n) := by
  have h := congrArg (PowerSeries.coeff (n+1)) resolvent_differential
  simpa only [mul_assoc, PowerSeries.coeff_ofNat_mul, coeff_seriesDx,
    coeff_resolvent, PowerSeries.coeff_succ_X_mul, map_add,
    PowerSeries.coeff_C_mul, coeff_iterate_seriesDx] using h


end WP.Analysis.DifferentialPolynomials
