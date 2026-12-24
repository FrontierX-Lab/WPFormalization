import Papers.WP.Proof.Intersection.SeriesEvolution

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

theorem series_two_ne_zero : (2 : JetSeries) ≠ 0 := by
  intro h
  have hh : (2 : Jet) = 0 := PowerSeries.C_injective
    (by simpa only [map_ofNat, map_zero] using h)
  norm_num at hh

/-- The derivative, with respect to the resolvent, of its quadratic equation. -/
def resolventLinearization (T : JetSeries) : JetSeries :=
  4*resolvent*T - PowerSeries.X *
    (8*PowerSeries.C (X 0)*resolvent*T +
      T*((seriesDx : JetSeries → JetSeries)^[2] resolvent) +
      resolvent*((seriesDx : JetSeries → JetSeries)^[2] T) -
      seriesDx resolvent * seriesDx T)

/-- The true evolutionary variation satisfies the linearized resolvent equation. -/
theorem resolventLinearization_evolution (p : Jet) :
    resolventLinearization (seriesEvolution p resolvent) =
      4*PowerSeries.X*PowerSeries.C p*resolvent^2 := by
  have h := congrArg (fun f : JetSeries => seriesEvolution p f) resolvent_quadratic
  have h4 : seriesEvolution p (4 : JetSeries) = 0 := (seriesEvolution p).map_natCast 4
  have h8 : seriesEvolution p (8 : JetSeries) = 0 := (seriesEvolution p).map_natCast 8
  have h2 : seriesEvolution p (2 : JetSeries) = 0 := (seriesEvolution p).map_natCast 2
  have h4' : evolution p (4 : Jet) = 0 := (evolution p).map_natCast 4
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    seriesEvolution_C, seriesEvolution_X, evolution_X, seriesEvolution_iterate_dx,
    seriesEvolution_dx, h4, h8, h2, h4', map_zero, smul_eq_mul,
    Function.iterate_zero_apply, mul_zero, zero_add, add_zero] at h
  have hh : 2*(resolventLinearization (seriesEvolution p resolvent) -
      4*PowerSeries.X*PowerSeries.C p*resolvent^2) = 0 := by
    simp only [resolventLinearization]
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left series_two_ne_zero)

/-- If all lower coefficients of a factor vanish, only its leading coefficient
contributes to this product coefficient. -/
theorem coeff_mul_of_lower_zero (f T : JetSeries) (n : ℕ)
    (h : ∀ k < n, PowerSeries.coeff k T = 0) :
    PowerSeries.coeff n (f*T) = PowerSeries.coeff 0 f * PowerSeries.coeff n T := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_single (0,n)
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have hpn : p.2 < n := by
      by_contra hh
      have : p.1 = 0 ∧ p.2 = n := by omega
      apply hne
      exact Prod.ext this.1 this.2
    rw [h p.2 hpn, mul_zero]
  · simp

/-- A coefficient vanishes when all relevant coefficients of one factor do. -/
theorem coeff_mul_of_le_zero (f T : JetSeries) (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k T = 0) :
    PowerSeries.coeff n (f*T) = 0 := by
  rw [coeff_mul_of_lower_zero f T n (fun k hk => h k (Nat.le_of_lt hk)), h n le_rfl,
    mul_zero]

/-- The linearized equation has no nonzero homogeneous solution. -/
theorem resolventLinearization_injective_zero (T : JetSeries)
    (h : resolventLinearization T = 0) : T = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hprod : PowerSeries.coeff n (resolvent*T) = PowerSeries.coeff n T := by
      rw [coeff_mul_of_lower_zero resolvent T n ih]
      simp
    have heq := congrArg (PowerSeries.coeff n) h
    cases n with
    | zero =>
      simp only [resolventLinearization, mul_assoc, map_sub,
        PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_zero_X_mul,
        map_zero, sub_zero] at heq
      rw [hprod] at heq
      exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
    | succ n =>
      have hz (k : ℕ) (hk : k ≤ n) : PowerSeries.coeff k T = 0 :=
        ih k (by omega)
      have hzD (k : ℕ) (hk : k ≤ n) : PowerSeries.coeff k (seriesDx T) = 0 := by
        simp only [coeff_seriesDx, hz k hk, map_zero]
      have hzDD (k : ℕ) (hk : k ≤ n) :
          PowerSeries.coeff k ((seriesDx : JetSeries → JetSeries)^[2] T) = 0 := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
          coeff_seriesDx, hz k hk, map_zero]
      have hzero : PowerSeries.coeff n
          (8*PowerSeries.C (X 0)*resolvent*T +
            T*((seriesDx : JetSeries → JetSeries)^[2] resolvent) +
            resolvent*((seriesDx : JetSeries → JetSeries)^[2] T) -
            seriesDx resolvent * seriesDx T) = 0 := by
        rw [map_sub, map_add, map_add, coeff_mul_of_le_zero _ T n hz,
          mul_comm T, coeff_mul_of_le_zero _ T n hz,
          coeff_mul_of_le_zero _ _ n hzDD, coeff_mul_of_le_zero _ _ n hzD]
        simp
      simp only [resolventLinearization, map_sub, PowerSeries.coeff_succ_X_mul,
        map_zero] at heq
      simp only [map_sub] at hzero
      rw [hzero, sub_zero, mul_assoc, PowerSeries.coeff_ofNat_mul, hprod] at heq
      exact (mul_eq_zero.mp heq).resolve_left (by norm_num)

theorem resolventLinearization_sub (T U : JetSeries) :
    resolventLinearization (T-U) = resolventLinearization T - resolventLinearization U := by
  simp only [resolventLinearization, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_sub]
  ring

theorem resolventLinearization_injective : Function.Injective resolventLinearization := by
  intro T U h
  apply sub_eq_zero.mp
  apply resolventLinearization_injective_zero
  rw [resolventLinearization_sub, h, sub_self]

/-- A tail satisfying the shifted Lenard equation supplies the exact resolvent variation. -/
theorem resolventLinearization_wronskian (W : JetSeries) (p : Jet)
    (hW : 4*seriesDx W = 4*PowerSeries.C p + PowerSeries.X *
      (4*PowerSeries.C (X 1)*W + 8*PowerSeries.C (X 0)*seriesDx W +
        (seriesDx : JetSeries → JetSeries)^[3] W)) :
    resolventLinearization (PowerSeries.X*(resolvent*seriesDx W-W*seriesDx resolvent)) =
      4*PowerSeries.X*PowerSeries.C p*resolvent^2 := by
  have hS := resolvent_differential
  simp only [resolventLinearization, Function.iterate_succ_apply',
    Function.iterate_zero_apply, map_sub, map_add, Derivation.leibniz, seriesDx_X,
    smul_eq_mul, mul_zero, add_zero] at *
  linear_combination PowerSeries.X*resolvent^2*hW - PowerSeries.X*resolvent*W*hS

end WP.Analysis.DifferentialPolynomials
