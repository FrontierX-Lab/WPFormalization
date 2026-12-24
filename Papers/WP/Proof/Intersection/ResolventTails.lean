import Papers.WP.Proof.Intersection.LinearizedResolvent

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The tail beginning at coefficient `m`, shifted down to degree zero. -/
def resolventTail (m : ℕ) : JetSeries :=
  PowerSeries.mk fun n => resolventCoefficient (m+n)

@[simp] theorem coeff_resolventTail (m n : ℕ) :
    PowerSeries.coeff n (resolventTail m) = resolventCoefficient (m+n) :=
  PowerSeries.coeff_mk _ _

theorem resolventTail_differential (m : ℕ) :
    4*seriesDx (resolventTail m) = 4*PowerSeries.C (dx (resolventCoefficient m)) +
      PowerSeries.X * (4*PowerSeries.C (X 1)*resolventTail m +
        8*PowerSeries.C (X 0)*seriesDx (resolventTail m) +
        (seriesDx : JetSeries → JetSeries)^[3] (resolventTail m)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_ofNat_mul, coeff_seriesDx, coeff_resolventTail,
      map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_zero_C,
      PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    simp only [mul_assoc, PowerSeries.coeff_ofNat_mul, coeff_seriesDx,
      coeff_resolventTail, map_add, PowerSeries.coeff_C, Nat.succ_ne_zero,
      ite_false, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, coeff_iterate_seriesDx]
    simpa only [Nat.add_assoc, mul_assoc] using resolventCoefficient_lenard (m+n)

/-- Uniform resolvent variation under every unnormalized Lenard flow. -/
theorem resolvent_evolution (m : ℕ) :
    seriesEvolution (dx (resolventCoefficient m)) resolvent =
      PowerSeries.X * (resolvent*seriesDx (resolventTail m) -
        resolventTail m*seriesDx resolvent) := by
  apply resolventLinearization_injective
  rw [resolventLinearization_evolution,
    resolventLinearization_wronskian _ _ (resolventTail_differential m)]

/-- Every evolutionary derivative is an explicit finite Wronskian sum. -/
theorem resolventCoefficient_evolution (m n : ℕ) :
    evolution (dx (resolventCoefficient m)) (resolventCoefficient (n+1)) =
      ∑ i ∈ Finset.range (n+1),
        (resolventCoefficient i * dx (resolventCoefficient (m+(n-i))) -
          resolventCoefficient (m+(n-i)) * dx (resolventCoefficient i)) := by
  have h := congrArg (PowerSeries.coeff (n+1)) (resolvent_evolution m)
  rw [coeff_seriesEvolution, coeff_resolvent, PowerSeries.coeff_succ_X_mul] at h
  simp only [map_sub, PowerSeries.coeff_mul, coeff_resolvent, coeff_seriesDx,
    coeff_resolventTail] at h
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p =>
    resolventCoefficient (m+p.1) * dx (resolventCoefficient p.2))] at h
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [Finset.sum_sub_distrib, Prod.swap, Nat.succ_eq_add_one] using h

end WP.Analysis.DifferentialPolynomials
