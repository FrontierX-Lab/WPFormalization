import Papers.WP.Proof.Intersection.FormalEvolutionHom

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

theorem iterate_dx_X (i n : ℕ) : (dx : Jet → Jet)^[n] (X i) = X (i+n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, dx_X, Nat.add_assoc]

@[simp] theorem kdvEvolution_zero : kdvEvolution 0 = dx := by
  simp only [kdvEvolution, zero_add, lenardDensity_one, dx_X]
  apply MvPolynomial.derivation_ext
  intro i
  simp only [evolution_X, iterate_dx_X, dx_X, Nat.add_comm]

/-- Actual solution in the ring of multivariate formal power series. -/
def formalKdVSolution (initial : ℕ → ℚ) : TimeSeries := formalEvolutionHom initial (X 0)

theorem pderiv_formalEvolutionHom (initial : ℕ → ℚ) (p : Jet) (k : ℕ) :
    MvPowerSeries.pderiv k (formalEvolutionHom initial p) =
      formalEvolutionHom initial (kdvEvolution k p) := pderiv_formalEvolution _ _ _

theorem formalEvolutionHom_X (initial : ℕ → ℚ) (i : ℕ) :
    formalEvolutionHom initial (X i) =
      (MvPowerSeries.pderiv 0 : TimeSeries → TimeSeries)^[i] (formalKdVSolution initial) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, pderiv_formalEvolutionHom, kdvEvolution_zero,
      dx_X]

theorem formalEvolutionHom_eq_aeval (initial : ℕ → ℚ) :
    formalEvolutionHom initial = MvPolynomial.aeval
      (fun i => (MvPowerSeries.pderiv 0 : TimeSeries → TimeSeries)^[i]
        (formalKdVSolution initial)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X, formalEvolutionHom_X]

/-- The constructed formal solution satisfies every normalized KdV equation. -/
theorem formalKdVSolution_equation (initial : ℕ → ℚ) (k : ℕ) :
    MvPowerSeries.pderiv k (formalKdVSolution initial) =
      MvPolynomial.aeval
        (fun i => (MvPowerSeries.pderiv 0 : TimeSeries → TimeSeries)^[i]
          (formalKdVSolution initial)) (dx (lenardDensity (k+1))) := by
  change MvPowerSeries.pderiv k (formalEvolutionHom initial (X 0)) = _
  rw [pderiv_formalEvolutionHom]
  simp only [kdvEvolution, evolution_X, Function.iterate_zero_apply]
  rw [formalEvolutionHom_eq_aeval]

/-- The first equation has exactly the intersection-theory coefficient `1/12`. -/
theorem formalKdVSolution_first_kdv (initial : ℕ → ℚ) :
    MvPowerSeries.pderiv 1 (formalKdVSolution initial) =
      formalKdVSolution initial * MvPowerSeries.pderiv 0 (formalKdVSolution initial) +
      algebraMap ℚ TimeSeries (1/12) *
        (MvPowerSeries.pderiv 0 : TimeSeries → TimeSeries)^[3] (formalKdVSolution initial) := by
  rw [formalKdVSolution_equation, lenardDensity_two, dx_densityTwo]
  simp [kdvOne]

theorem iteratedFlows_single (k n : ℕ) (p : Jet) :
    iteratedFlows (Finsupp.single k n) p = (kdvEvolution k : Jet → Jet)^[n] p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finsupp.single_add, iteratedFlows_add_single, ih, Function.iterate_succ_apply']

@[simp] theorem multiFactorial_single (k n : ℕ) :
    multiFactorial (Finsupp.single k n) = n.factorial := by
  exact Finsupp.prod_single_index (a := k) (b := n)
    (h := fun (_ : ℕ) (j : ℕ) => Nat.factorial j) rfl

/-- The restriction to the spatial axis realizes the prescribed entire initial jet. -/
theorem formalKdVSolution_initial_axis (initial : ℕ → ℚ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) (formalKdVSolution initial) =
      initial n / (n.factorial : ℚ) := by
  simp [formalKdVSolution, coeff_formalEvolution, iteratedFlows_single, iterate_dx_X]

/-- The Witten--Kontsevich spatial initial data `u(x,0,...) = x`. -/
def topologicalInitialJet (i : ℕ) : ℚ := if i = 1 then 1 else 0

def topologicalKdVSolution : TimeSeries := formalKdVSolution topologicalInitialJet

theorem topologicalKdVSolution_initial_axis (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) topologicalKdVSolution =
      if n = 1 then 1 else 0 := by
  rw [topologicalKdVSolution, formalKdVSolution_initial_axis]
  by_cases hn : n = 1 <;> simp [topologicalInitialJet, hn]

end WP.Analysis.DifferentialPolynomials
