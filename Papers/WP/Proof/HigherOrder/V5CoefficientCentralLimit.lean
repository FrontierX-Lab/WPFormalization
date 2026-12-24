import Papers.WP.Proof.Probability.V5CoefficientCDFConvergence
import Papers.WP.Proof.Probability.V5CoefficientLogMGFConvergence
import Papers.WP.Proof.HigherOrder.V5FiniteGenusCLTComponent

/-! The complete original CLT/MGF bundle on the actual numerical coefficients.
The two limits are proved for the literal formulas, including unstable prefixes. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.V5.Stage1.CoefficientLaw Set Filter MeasureTheory
open scoped Topology

theorem coefficient_central_limit_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
  (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ x ∈ Ioo (0:ℝ) xCritical,
        |euler (fun z => Real.log (markedF P g p z)) x-(complexity g p:ℝ)*Psi x| ≤ C*Psi x) ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, ∀ u : ℝ,
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        x*Real.exp (u/σ) ∈ Ioo (0:ℝ) xCritical →
        Real.log (∑' k : ℕ, cuspMass P g p k x*Real.exp (u*((k:ℝ)-h*Psi x)/σ)) =
          ∫ s in (0:ℝ)..(u/σ),
            h*Psi (x*Real.exp s)-h*Psi x+
              (euler (fun z => Real.log (markedF P g p z)) (x*Real.exp s)-h*Psi (x*Real.exp s)))) ∧
    (∀ (gs : ℕ → ℕ) (xs : ℕ → ℝ),
      (∀ n, xs n ∈ Ioo (0:ℝ) xCritical) →
      Tendsto (fun n => (complexity (gs n) p:ℝ)) atTop atTop →
      Tendsto (fun n => (complexity (gs n) p:ℝ)*Psi (xs n)) atTop atTop →
      (∀ t : ℝ, Tendsto (fun n => ∑' k : ℕ,
        if ((k:ℝ)-(complexity (gs n) p:ℝ)*Psi (xs n))/
          Real.sqrt ((complexity (gs n) p:ℝ)*euler Psi (xs n)) ≤ t
        then cuspMass P (gs n) p k (xs n) else 0) atTop
        (𝓝 (∫ z in Iic t, Real.exp (-z^2/2)/Real.sqrt (2*Real.pi)))) ∧
      (∀ u : ℝ, Tendsto (fun n => Real.log (momentSeries P (gs n) p (xs n)
        ((complexity (gs n) p:ℝ)*Psi (xs n))
        (Real.sqrt ((complexity (gs n) p:ℝ)*euler Psi (xs n))) u)) atTop (𝓝 (u^2/2)))) := by
  refine ⟨coefficient_central_limit_finite_genus_proved P p hp,?_⟩
  intro gs xs hx hh hμ
  exact ⟨actual_coefficient_cdf_tendsto P p hp gs xs hx hh hμ,
    actual_log_mgf_tendsto P p hp gs xs hx hh hμ⟩

end WP.V5.Stage1.CoefficientCLT
