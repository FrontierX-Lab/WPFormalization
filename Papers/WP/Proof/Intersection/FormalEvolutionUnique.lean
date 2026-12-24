import Papers.WP.Proof.Intersection.NormalizedSolution

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The actual formal evolution is uniquely determined by its initial jet and
all KdV differential equations. The preceding modules construct that map. -/
theorem formalEvolutionHom_unique (initial : ℕ → ℚ) (H : Jet →ₐ[ℚ] TimeSeries)
    (h0 : ∀ p, MvPowerSeries.coeff 0 (H p) = MvPolynomial.eval initial p)
    (hD : ∀ k p, MvPowerSeries.pderiv k (H p) = H (kdvEvolution k p)) :
    H = formalEvolutionHom initial := by
  have hc (d : ℕ →₀ ℕ) (p : Jet) :
      MvPowerSeries.coeff d (H p) = MvPowerSeries.coeff d (formalEvolutionHom initial p) := by
    induction d using multiIndex_induction generalizing p with
    | h0 => simpa using h0 p
    | hs d k ih =>
      have h : MvPowerSeries.coeff d (MvPowerSeries.pderiv k (H p)) =
          MvPowerSeries.coeff d (MvPowerSeries.pderiv k (formalEvolutionHom initial p)) := by
        rw [hD, pderiv_formalEvolutionHom]
        exact ih _
      simp only [MvPowerSeries.coeff_pderiv] at h
      exact (mul_right_cancel₀ (by positivity : (d k : ℚ)+1 ≠ 0)) h
  apply AlgHom.ext
  intro p
  exact MvPowerSeries.ext fun d => hc d p

end WP.Analysis.DifferentialPolynomials
