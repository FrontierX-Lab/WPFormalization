import Papers.WP.Proof.Intersection.NormalizedLenard

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- Evolutionary differentiation of every spectral-series coefficient. -/
def seriesEvolution (p : Jet) : Derivation ℚ JetSeries JetSeries where
  toFun f := PowerSeries.mk fun n => evolution p (PowerSeries.coeff n f)
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp
  map_smul' a f := by
    apply PowerSeries.ext
    intro n
    simp
  map_one_eq_zero' := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.mk fun k => evolution p (PowerSeries.coeff k 1)) = _
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs <;> simp
  leibniz' f g := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.mk fun k => evolution p (PowerSeries.coeff k (f*g))) =
      PowerSeries.coeff n (f * PowerSeries.mk (fun k => evolution p (PowerSeries.coeff k g)) +
        g * PowerSeries.mk (fun k => evolution p (PowerSeries.coeff k f)))
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun q => PowerSeries.coeff q.1 g * evolution p (PowerSeries.coeff q.2 f))

@[simp] theorem coeff_seriesEvolution (p : Jet) (f : JetSeries) (n : ℕ) :
    PowerSeries.coeff n (seriesEvolution p f) = evolution p (PowerSeries.coeff n f) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k => evolution p (PowerSeries.coeff k f)) = _
  exact PowerSeries.coeff_mk n _

@[simp] theorem seriesEvolution_C (p q : Jet) :
    seriesEvolution p (PowerSeries.C q) = PowerSeries.C (evolution p q) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesEvolution, PowerSeries.coeff_C]
  split_ifs <;> simp

@[simp] theorem seriesEvolution_X (p : Jet) :
    seriesEvolution p (PowerSeries.X : JetSeries) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesEvolution, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

/-- Evolution commutes with spatial differentiation coefficient by coefficient. -/
theorem seriesEvolution_dx (p : Jet) (f : JetSeries) :
    seriesEvolution p (seriesDx f) = seriesDx (seriesEvolution p f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesEvolution, coeff_seriesDx]
  exact (dx_evolution_commute p (PowerSeries.coeff n f)).symm

theorem seriesEvolution_iterate_dx (p : Jet) (f : JetSeries) (k : ℕ) :
    seriesEvolution p ((seriesDx : JetSeries → JetSeries)^[k] f) =
      (seriesDx : JetSeries → JetSeries)^[k] (seriesEvolution p f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', seriesEvolution_dx, ih,
      Function.iterate_succ_apply']

end WP.Analysis.DifferentialPolynomials
