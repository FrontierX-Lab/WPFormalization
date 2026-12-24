import Papers.WP.Proof.Intersection.DifferentialPolynomials
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

abbrev JetSeries := PowerSeries Jet

/-- Coefficientwise spatial differentiation of a formal spectral series. -/
def seriesDx : Derivation ℚ JetSeries JetSeries where
  toFun f := PowerSeries.mk fun n => dx (PowerSeries.coeff n f)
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
    change PowerSeries.coeff n (PowerSeries.mk fun k => dx (PowerSeries.coeff k 1)) = _
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs <;> simp
  leibniz' f g := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.mk fun k => dx (PowerSeries.coeff k (f*g))) =
      PowerSeries.coeff n (f * PowerSeries.mk (fun k => dx (PowerSeries.coeff k g)) +
        g * PowerSeries.mk (fun k => dx (PowerSeries.coeff k f)))
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun p => PowerSeries.coeff p.1 g * dx (PowerSeries.coeff p.2 f))

@[simp] theorem coeff_seriesDx (f : JetSeries) (n : ℕ) :
    PowerSeries.coeff n (seriesDx f) = dx (PowerSeries.coeff n f) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k => dx (PowerSeries.coeff k f)) = _
  exact PowerSeries.coeff_mk n (fun k => dx (PowerSeries.coeff k f))

@[simp] theorem seriesDx_C (p : Jet) : seriesDx (PowerSeries.C p) = PowerSeries.C (dx p) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesDx, PowerSeries.coeff_C]
  split_ifs <;> simp

@[simp] theorem seriesDx_X : seriesDx (PowerSeries.X : JetSeries) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_seriesDx, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

@[simp] theorem coeff_iterate_seriesDx (f : JetSeries) (n k : ℕ) :
    PowerSeries.coeff n ((seriesDx : JetSeries → JetSeries)^[k] f) =
      (dx : Jet → Jet)^[k] (PowerSeries.coeff n f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', coeff_seriesDx, ih]


end WP.Analysis.DifferentialPolynomials
