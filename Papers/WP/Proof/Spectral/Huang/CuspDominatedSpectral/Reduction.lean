import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ActualTests

/-! Exact paper-OWN finite-Q reduction proposition. This is an explicit
internal reduction premise, not a normal geometry field or ordinary leaf.
The final source theorem must obtain its inhabitant from Root's proof. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
universe u v w
namespace WP.V5.Spectral.CuspDominated
open WP WP.External CriticalCountProof CriticalMeanProof
open MeasureTheory Set Polynomial Real

abbrev FiniteQReduction {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
    (S : SpectralGeometry H) (b : HuangBump) (psi : ℝ → ℝ) : Prop :=
  ∀ (d : HuangPolynomialData G H A b) (M : ℝ), 0 ≤ M →
      ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
        ∀ (g n Q : ℕ), 3 ≤ g → 1 ≤ n → 1 ≤ Q → g ≤ n →
          (∫ X : G.Moduli g n (fun _ => 0),
            |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length|
              ∂wpProbability G g n) ≤ M * (n : ℝ) →
          ∀ (p : Polynomial ℝ) (delta : ℝ), 0 ≤ delta →
            (Polynomial.X * p).natDegree ≤ Q →
            (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - testQuotient psi x| ≤ delta) →
            Integrable (fun X : G.Moduli g n (fun _ => 0) =>
              exceptionalStatistic S b X (fun x => x*testQuotient psi x))
              (wpProbability G g n) ∧
            Integrable (fun X : G.Moduli g n (fun _ => 0) =>
              huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
                ((Q : ℝ)*d.length)) (wpProbability G g n) ∧
            (∫ X : G.Moduli g n (fun _ => 0),
              |exceptionalStatistic S b X (fun x => x*testQuotient psi x) / (n : ℝ)-
                huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
                  ((Q : ℝ)*d.length) / (n : ℝ)| ∂wpProbability G g n) ≤
                C*((1+(Q : ℝ)^2)*delta+exp (-c*(Q : ℝ))+1/(n : ℝ))

end WP.V5.Spectral.CuspDominated
