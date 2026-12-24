import Papers.WP.Proof.HigherOrder.V5GaussianJetScaling
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma gaussian_functional_mul_monomial (F:Polynomial ℝ) (q:ℕ) (a:ℝ) :
    gaussianFunctional (F*Polynomial.monomial q a)=a*shiftedGaussianR q F := by
  induction F using Polynomial.induction_on' with
  | add F G ihF ihG =>
    rw [add_mul,gaussianFunctional_add,ihF,ihG,shiftedGaussianR_add,mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_mul_monomial,gaussianFunctional_monomial,shiftedGaussianR_monomial]
    change (c*a)*gaussianMoment (n+q)=a*(c*gaussianMoment (n+q))
    ring

lemma gaussian_functional_finset_sum {ι:Type*} (s:Finset ι) (F:ι→Polynomial ℝ) :
    gaussianFunctional (∑ i∈s,F i)=∑ i∈s,gaussianFunctional (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianFunctional]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,gaussianFunctional_add,ih]

lemma gaussian_functional_marked_mixed (P:PsiTheory) (p n m:ℕ) (x:ℝ) :
    gaussianFunctional (extractionExpPolynomial p x n*markedTaylorPolynomial P p x m)=
      ∑ s∈Finset.range (m/2+1),
        (((euler^[m-2*s]) (fun t=>markedCoefficient P p s (inverseY t))) x)/
          ((m-2*s).factorial*(Real.sqrt (euler Psi x))^(m-2*s))*
          shiftedGaussianR (m-2*s) (extractionExpPolynomial p x n) := by
  simp only [markedTaylorPolynomial,Finset.mul_sum]
  rw [gaussian_functional_finset_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact gaussian_functional_mul_monomial _ _ _
end WP.HigherOrder.V5
