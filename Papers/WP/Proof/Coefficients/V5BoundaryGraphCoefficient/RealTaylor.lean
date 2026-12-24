import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Products

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundaryGraph
open Filter WP.V5.Stage1.GraphCoefficient
open scoped BigOperators Topology

lemma cuspSeries_complex_taylor (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) :
    PowerSeries.map Complex.ofRealHom (cuspSeries P g p) =
      Analysis.taylor (iteratedDeriv p (Phi P g)) := by
  ext n
  simp only [PowerSeries.coeff_map,cuspSeries,PowerSeries.coeff_mk,Analysis.taylor_coeff]
  change Complex.ofReal (realCoeff (iteratedDeriv p (Phi P g)) n) = coeff (iteratedDeriv p (Phi P g)) n
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using
      ((marked_positiveJets P g p hp).coefficient_nonneg n).2.symm

lemma taylor_finite_product {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    Analysis.taylor (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, Analysis.taylor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,map_one] using Analysis.taylor_const (1 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Analysis.taylor_mul (hf i (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_prod _ (fun k hk => hf k (Finset.mem_insert_of_mem hk)))]
    rw [ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

lemma cusp_product_coefficient (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (n : ℕ) :
    PowerSeries.coeff n (∏ i, cuspSeries P (a i) (p i)) =
      realCoeff (exteriorProduct P p a) n := by
  have hmap : PowerSeries.map Complex.ofRealHom (∏ i, cuspSeries P (a i) (p i)) =
      Analysis.taylor (exteriorProduct P p a) := by
    rw [map_prod]
    calc
      _ = ∏ i, Analysis.taylor (iteratedDeriv (p i) (Phi P (a i))) := by
        apply Finset.prod_congr rfl
        intro i _
        exact cuspSeries_complex_taylor P (a i) (p i) (hp i)
      _ = _ := (taylor_finite_product Finset.univ _ (fun i _ =>
        marked_generating_analytic_disk P (a i) (p i) 0
          (by simpa only [Metric.mem_ball,dist_zero_right,norm_zero] using Analysis.xCritical_pos_parameter))).symm
  have he := congrArg (PowerSeries.coeff n) hmap
  simp only [PowerSeries.coeff_map,Analysis.taylor_coeff] at he
  change Complex.ofReal (PowerSeries.coeff n (∏ i, cuspSeries P (a i) (p i))) = coeff (exteriorProduct P p a) n at he
  apply Complex.ofReal_injective
  rw [he]
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using
      ((product_positiveJets P p a hp).coefficient_nonneg n).2

end WP.V5.Stage1.BoundaryGraph
