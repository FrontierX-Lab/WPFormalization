import Papers.WP.Proof.HigherOrder.V5GaussianMixedOriginBounds
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder Filter Asymptotics
open scoped Topology

lemma actual_numerator_mixed_difference (P:PsiTheory) (p j:ℕ) (x:ℝ) :
    PowerSeries.coeff (2*j) (extractionNumerator P p x)-gaussianModelCoefficient p j x=
      ∑ n∈Finset.range (2*j),gaussianFunctional
        (extractionExpPolynomial p x n*markedTaylorPolynomial P p x (2*j-n)) := by
  simp only [extractionNumerator,PowerSeries.coeff_mk,Finset.sum_range_succ,Nat.sub_self,
    markedTaylorPolynomial_zero,mul_one,gaussianFunctional_add,gaussian_functional_finset_sum,
    gaussianModelCoefficient]
  ring

lemma numerator_mixed_origin_bound (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) (j:ℕ) (hj:1 ≤ j) :
    (fun x:ℝ=>PowerSeries.coeff (2*j) (extractionNumerator P p x)-gaussianModelCoefficient p j x)
      =O[𝓝[>] (0:ℝ)] originInverseWeight (2*j-2) := by
  have he : (fun x:ℝ=>PowerSeries.coeff (2*j) (extractionNumerator P p x)-gaussianModelCoefficient p j x)=
      ∑ n∈Finset.range (2*j),(fun x:ℝ=>gaussianFunctional
        (extractionExpPolynomial p x n*markedTaylorPolynomial P p x (2*j-n))) := by
    funext x
    simpa only [Finset.sum_apply] using actual_numerator_mixed_difference P p j x
  rw [he]
  apply IsBigO.sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  exact marked_gaussian_mixed_origin_bound P p hp n (2*j-n) (2*j-2) (by omega) (by omega)
end WP.HigherOrder.V5
