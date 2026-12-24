import Papers.WP.Proof.Intersection.FormalString

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The coefficientwise finite formal sum `Σₖ tₖ₊₁ fₖ`. Each fixed monomial
receives contributions only from variables in its finite support. -/
def shiftedTimes (f : ℕ → TimeSeries) : TimeSeries := fun d =>
  ∑ k ∈ d.support, MvPowerSeries.coeff (d-Finsupp.single k 1)
    (if k = 0 then 0 else f (k-1))

@[simp] theorem coeff_shiftedTimes (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (shiftedTimes f) =
      ∑ k ∈ d.support, MvPowerSeries.coeff (d-Finsupp.single k 1)
        (if k = 0 then 0 else f (k-1)) := rfl

/-- This coefficient definition is literally multiplication by each indicated time. -/
theorem coeff_shiftedTimes_as_products (f : ℕ → TimeSeries) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (shiftedTimes f) =
      ∑ k ∈ d.support, MvPowerSeries.coeff d
        (MvPowerSeries.X k * (if k = 0 then 0 else f (k-1))) := by
  rw [coeff_shiftedTimes]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : Finsupp.single k 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, ite_eq_left hk', one_mul]

/-- The topological string operator intertwines with potential translation on
all polynomial observables of the constructed formal solution. -/
theorem formalEvolution_string (p : Jet) :
    MvPowerSeries.pderiv 0 (formalEvolution topologicalInitialJet p) =
      formalEvolution topologicalInitialJet (evolution 1 p) +
      shiftedTimes (fun k => MvPowerSeries.pderiv k (formalEvolution topologicalInitialJet p)) := by
  apply MvPowerSeries.ext
  intro d
  rw [formalEvolution_string_coefficient, map_add, coeff_shiftedTimes]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => simp [loweredFlow]
  | succ k => simp [loweredFlow, pderiv_formalEvolution]

/-- String holds for the actual normalized KdV solution, with the exact constant one. -/
theorem topologicalKdVSolution_string :
    MvPowerSeries.pderiv 0 topologicalKdVSolution = 1 +
      shiftedTimes (fun k => MvPowerSeries.pderiv k topologicalKdVSolution) := by
  have h := formalEvolution_string (X 0)
  simpa only [topologicalKdVSolution, formalKdVSolution, formalEvolutionHom_apply,
    evolution_X, Function.iterate_zero_apply, formalEvolution_one] using h

/-- The first row of the prospective tau Hessian, already an actual closed one-form. -/
def firstTauRow (k : ℕ) : TimeSeries :=
  formalEvolutionHom topologicalInitialJet (lenardDensity (k+1))

@[simp] theorem firstTauRow_zero : firstTauRow 0 = topologicalKdVSolution := by
  simp only [firstTauRow, zero_add, lenardDensity_one, topologicalKdVSolution, formalKdVSolution]

theorem firstTauRow_closed (k l : ℕ) :
    MvPowerSeries.pderiv k (firstTauRow l) = MvPowerSeries.pderiv l (firstTauRow k) := by
  simp only [firstTauRow, pderiv_formalEvolutionHom, kdvEvolution]
  rw [lenardDensity_tau_symmetry]

theorem firstTauRow_string (k : ℕ) :
    MvPowerSeries.pderiv 0 (firstTauRow (k+1)) = firstTauRow k +
      shiftedTimes (fun j => MvPowerSeries.pderiv j (firstTauRow (k+1))) := by
  have h := formalEvolution_string (lenardDensity (k+1+1))
  rw [lenardDensity_translation] at h
  exact h

end WP.Analysis.DifferentialPolynomials
