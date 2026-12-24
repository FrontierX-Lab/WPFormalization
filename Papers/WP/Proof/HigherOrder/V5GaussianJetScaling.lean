import Papers.WP.Proof.HigherOrder.V5GaussianJetPolynomialBounds
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

def finitePolynomialJetExp (L:ℕ→Polynomial ℝ) (N:ℕ) : Polynomial ℝ :=
  ∑ j∈Finset.range (N+1),Polynomial.C ((j.factorial:ℝ)⁻¹)*PowerSeries.coeff N ((PowerSeries.mk L)^j)

lemma shiftedGaussianR_C_mul (q:ℕ) (c:ℝ) (F:Polynomial ℝ) :
    shiftedGaussianR q (Polynomial.C c*F)=c*shiftedGaussianR q F := by
  induction F using Polynomial.induction_on' with
  | add F G ihF ihG => rw [mul_add,shiftedGaussianR_add,ihF,ihG,shiftedGaussianR_add,mul_add]
  | monomial n a =>
    rw [Polynomial.C_mul_monomial,shiftedGaussianR_monomial,shiftedGaussianR_monomial]
    ring

lemma finitePolynomialJetExp_rescale (L:ℕ→Polynomial ℝ) (N:ℕ) (ε:ℝ) :
    finitePolynomialJetExp (fun n => Polynomial.C (ε^n)*L n) N=
      Polynomial.C (ε^N)*finitePolynomialJetExp L N := by
  have hs : PowerSeries.mk (fun n => Polynomial.C (ε^n)*L n)=
      PowerSeries.rescale (Polynomial.C ε) (PowerSeries.mk L) := by
    ext n
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_rescale,←map_pow]
  unfold finitePolynomialJetExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs,←map_pow,PowerSeries.coeff_rescale]
  simp only [←map_pow]
  ring

lemma twoMonomialLog_rescale (a b:ℕ→ℝ) (ε:ℝ) (n:ℕ) :
    twoMonomialLog (fun i => ε^i*a i) (fun i => ε^i*b i) n=
      Polynomial.C (ε^n)*twoMonomialLog a b n := by
  by_cases hn:n=0
  · simp [twoMonomialLog,hn]
  · simp only [twoMonomialLog,ite_eq_right hn,mul_add,Polynomial.C_mul_monomial]

lemma shifted_gaussian_jet_scaling (a b:ℕ→ℝ) (N q:ℕ) (ε:ℝ) :
    shiftedGaussianR q (finitePolynomialJetExp (twoMonomialLog (fun i=>ε^i*a i) (fun i=>ε^i*b i)) N)=
      ε^N*shiftedGaussianR q (finitePolynomialJetExp (twoMonomialLog a b) N) := by
  have he : twoMonomialLog (fun i=>ε^i*a i) (fun i=>ε^i*b i)=
      fun n => Polynomial.C (ε^n)*twoMonomialLog a b n := funext (twoMonomialLog_rescale a b ε)
  rw [he,finitePolynomialJetExp_rescale,shiftedGaussianR_C_mul]

lemma gaussian_jet_scaled_bound (N q:ℕ) (B:ℝ) :
    ∃ C:ℝ, 0 < C ∧ ∀ (a b:ℕ→ℝ) (ε:ℝ),
      (∀ n ≤ N, |ε^n*a n| ≤ B ∧ |ε^n*b n| ≤ B) →
      |ε^N*shiftedGaussianR q (finitePolynomialJetExp (twoMonomialLog a b) N)| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := gaussian_jet_fixed_order_bound N q B
  refine ⟨C,hC,?_⟩
  intro a b ε hab
  rw [←shifted_gaussian_jet_scaling]
  exact hbound _ _ hab
end WP.HigherOrder.V5
