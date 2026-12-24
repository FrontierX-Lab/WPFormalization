import Papers.WP.Proof.V5.ShortCurves.Proofs.WpMixture.Normalization

/-! The original probability generating function of the actual WP mixture,
for every stable closed genus and the complete physical parameter interval.
The actual mixture on the disjoint union of surface moduli is retained. -/

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortWpMixture
open WP WP.External WP.BoltzmannWp MeasureTheory Set
open scoped ENNReal Topology

lemma actual_wp_mixture_pgf_at_weight {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) (hg : 2 ≤ g)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫ X, z ^ X.1 ∂wpMixture G g x) =
      markedF P g 0 (x * z) / markedF P g 0 x := by
  let : ∀ n, IsProbabilityMeasure (wpProbability G g n) :=
    fun n => actual_wp_probability P G g hg n
  have hf : Measurable (fun X : Surface G g => z ^ X.1) :=
    Probability.measurable_sigmaElim _ (fun n => by
      change Measurable (fun _ : G.Moduli g n (fun _ => 0) => z ^ n)
      exact measurable_const)
  have hbound : ∀ X : Surface G g, ‖z ^ X.1‖ ≤ 1 := by
    intro X
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  have hi : Integrable (fun X : Surface G g => z ^ X.1) (wpMixture G g x) :=
    Probability.integrable_sigmaMixture_bounded (countPMF P g x)
      (fun n => wpProbability G g n) _ hf 1 hbound
  have hd := BoltzmannCusp.weight_probability_data P g hg
    (ShortTight.unmarked_origin_pos P g hg) x hx
    (ShortTight.unmarked_cusp_positive P g hg x hx)
  rw [wpMixture_integral G g x _ hi]
  calc
    _ = ∑' n, BoltzmannCusp.weight P g x n * z ^ n := by
      apply tsum_congr
      intro n
      rw [actual_coefficient_count_weights P g hg x hx n,
        ENNReal.toReal_ofReal (hd.1 n)]
      simp
    _ = _ := (hd.2.2 z hz).tsum_eq

/-- Complete public physical-μ target, including μ=0 and both z endpoints. -/
theorem boltzmann_wp_probability_generating_function_proved
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) muCritical)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫ X, z ^ X.1 ∂wpMixture G g (parameter μ)) =
      markedF P g 0 (parameter μ * z) / markedF P g 0 (parameter μ) := by
  exact actual_wp_mixture_pgf_at_weight G g hg (parameter μ) (parameter_physical μ hμ) z hz

end WP.V5.Stage1.ShortWpMixture
