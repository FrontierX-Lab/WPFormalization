import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ActualFactors
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Definitions

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set Filter PositiveConvolution
open scoped Topology BigOperators

lemma product_analyticAt (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (exteriorProduct P p a) z := by
  apply Finset.analyticAt_fun_prod
  intro i _
  exact marked_generating_analytic_disk P (a i) (p i) z
    (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

lemma residual_analyticAt (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (exteriorResidual P p a) z := by
  apply Finset.analyticAt_fun_prod
  intro i _
  exact convolutionR_analyticAt_disk P (a i) (p i) z hz

lemma product_positiveJets (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) : PositiveJets (exteriorProduct P p a) := by
  apply PositiveJets.prod
  · intro i _
    exact marked_generating_analytic_disk P (a i) (p i) 0
      (by simpa only [Metric.mem_ball,dist_zero_right,norm_zero] using Analysis.xCritical_pos_parameter)
  · intro i _
    exact marked_positiveJets P (a i) (p i) (hp i)

lemma residual_product_positiveJets (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) : PositiveJets (exteriorResidual P p a) := by
  apply PositiveJets.prod
  · intro i _
    exact convolutionR_analyticAt_disk P (a i) (p i) 0
      (by simpa only [norm_zero] using Analysis.xCritical_pos_parameter)
  · intro i _
    exact residual_positiveJets P (a i) (p i) (hp i)

lemma residual_product_real_positive (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (exteriorResidual P p a (x : ℂ)).re ∧
      (exteriorResidual P p a (x : ℂ)).im = 0 := by
  have he : exteriorResidual P p a (x : ℂ) =
      Complex.ofReal (∏ i, (convolutionR P (a i) (p i) (x : ℂ)).re) := by
    rw [exteriorResidual,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (residual_positive_real P (a i) (p i) (hp i) x hx).2
  rw [he,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨Finset.prod_pos (fun i _ => (residual_positive_real P (a i) (p i) (hp i) x hx).1),rfl⟩

lemma product_exact_factorization (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    exteriorProduct P p a z = universalV P z^(exteriorComplexity p a) * exteriorResidual P p a z := by
  rw [exteriorProduct,exteriorComplexity,exteriorResidual,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact marked_exact_factorization P (a i) (p i) z hz

lemma residual_product_hasSum (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun j => coeff (exteriorResidual P p a) j * z^j) (exteriorResidual P p a z) :=
  analytic_ball_hasSum _ xCritical Analysis.xCritical_pos_parameter (residual_analyticAt P p a) z hz

end WP.V5.Stage1.GraphCoefficient
