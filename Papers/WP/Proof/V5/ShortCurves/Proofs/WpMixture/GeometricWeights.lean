import Papers.WP.Proof.V5.ShortCurves.Proofs.WpMixture.Normalization

/-! The actual coefficient sampler is identified with the physical geometric
WP Boltzmann weights for every stable closed genus, including zero cusp weight.
This is a proof about the original measure on the original moduli disjoint union. -/

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortWpMixture
open WP WP.External WP.BoltzmannWp MeasureTheory Set
open scoped ENNReal Topology

lemma actual_geometric_count_weights {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) (hg : 2 ≤ g)
    (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) muCritical) (n : ℕ) :
    countPMF P g (parameter μ) n =
      ENNReal.ofReal (rawWeight G g μ n / partition G g μ) := by
  rw [actual_coefficient_count_weights P g hg (parameter μ) (parameter_physical μ hμ) n,
    normalized_rawWeight_eq G g hg μ hμ
      (ShortTight.unmarked_cusp_positive P g hg (parameter μ) (parameter_physical μ hμ)).ne' n]

lemma actual_geometric_mixture_formula {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) (hg : 2 ≤ g)
    (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) muCritical)
    (s : Set (Surface G g)) (hs : MeasurableSet s) :
    wpMixture G g (parameter μ) s =
      ∑' n, ENNReal.ofReal (rawWeight G g μ n / partition G g μ) *
        wpProbability G g n ((@Sigma.mk ℕ (fun m => G.Moduli g m (fun _ => 0)) n) ⁻¹' s) := by
  rw [wpMixture_apply G g (parameter μ) s hs]
  apply tsum_congr
  intro n
  rw [actual_geometric_count_weights G g hg μ hμ n]

end WP.V5.Stage1.ShortWpMixture
