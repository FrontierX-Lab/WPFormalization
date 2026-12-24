import Papers.WP.Proof.HigherOrder.V5GaussianPhysicalCoefficientIdentification

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The literal fixed-s summand in the source CG2 Taylor product. -/
def gaussianFixedAmplitudeNumeratorPolynomial (P : PsiTheory) (p s : ℕ) (x : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n+1),extractionExpPolynomial p x i*fixedMarkedTaylorMonomial P p s (n-i) x

lemma gaussian_fixed_marked_taylor_monomial_jets (P : PsiTheory) (p s : ℕ) (x : ℝ) (w : ℂ)
    (Γ : ℂ → ℂ) (hΓ : AnalyticAt ℂ Γ (x:ℂ))
    (hΓr : (fun t : ℝ => Γ (t:ℂ))=ᶠ[𝓝 x]
      (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ))) (n : ℕ) :
    WP.coeff (fun τ : ℂ => Γ ((x:ℂ)*Complex.exp ((Complex.I*w/(Real.sqrt (euler Psi x):ℂ))*τ))) n=
      Polynomial.eval₂ Complex.ofRealHom (Complex.I*w) (fixedMarkedTaylorMonomial P p s n x) := by
  have hreal : AnalyticAt ℝ (fun t : ℝ => markedCoefficient P p s (inverseY t)) x :=
    analyticAt_real_of_complex_trace Γ _ x hΓ hΓr
  rw [coeff_exponential_tilt_real_jets Γ _ x _ hΓ hreal hΓr n,
    fixedMarkedTaylorMonomial,Polynomial.eval₂_monomial]
  simp only [Complex.ofRealHom_eq_coe]
  push_cast
  simp only [div_pow,mul_pow]
  ring

lemma gaussian_fixed_amplitude_actual_tilt_jets (P : PsiTheory) (p s : ℕ) (x : ℝ) (w : ℂ)
    (S B β Γ : ℂ → ℂ)
    (hS : AnalyticAt ℂ S (x:ℂ)) (hB : AnalyticAt ℂ B (x:ℂ))
    (hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (extractionS t:ℂ)))
    (hBr : (fun t : ℝ => B (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (Real.log (extractionB p t):ℂ)))
    (hvar : 0 < euler Psi x) (hβ : AnalyticAt ℂ β 0) (hβ0 : β 0=0)
    (hfac : centeredExponentialSlice S (x:ℂ) (Complex.I/(Real.sqrt (euler Psi x):ℂ))=ᶠ[𝓝 0]
      (fun u : ℂ => u^2*(β u-(1/2:ℂ))))
    (hΓ : AnalyticAt ℂ Γ (x:ℂ))
    (hΓr : (fun t : ℝ => Γ (t:ℂ))=ᶠ[𝓝 x]
      (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ))) (n : ℕ) :
    WP.coeff (fun τ : ℂ => Complex.exp (w^2*β (τ*w)+
      (B ((x:ℂ)*Complex.exp ((Complex.I*w/(Real.sqrt (euler Psi x):ℂ))*τ))-B (x:ℂ)))*
        Γ ((x:ℂ)*Complex.exp ((Complex.I*w/(Real.sqrt (euler Psi x):ℂ))*τ))) n=
      Polynomial.eval₂ Complex.ofRealHom (Complex.I*w) (gaussianFixedAmplitudeNumeratorPolynomial P p s x n) := by
  let c : ℂ := Complex.I*w/(Real.sqrt (euler Psi x):ℂ)
  let E : ℂ → ℂ := fun τ => Complex.exp (w^2*β (τ*w)+(B ((x:ℂ)*Complex.exp (c*τ))-B (x:ℂ)))
  let G : ℂ → ℂ := fun τ => Γ ((x:ℂ)*Complex.exp (c*τ))
  have hb : AnalyticAt ℂ (fun τ : ℂ => β (τ*w)) 0 := hβ.comp_of_eq (by fun_prop) (by simp)
  have hBt : AnalyticAt ℂ (fun τ : ℂ => B ((x:ℂ)*Complex.exp (c*τ))) 0 := hB.comp_of_eq (by fun_prop) (by simp)
  have hE : AnalyticAt ℂ E 0 := ((analyticAt_const.mul hb).add (hBt.sub analyticAt_const)).cexp
  have hG : AnalyticAt ℂ G 0 := hΓ.comp_of_eq (by fun_prop) (by simp)
  exact coeff_product_polynomial_evaluation E G hE hG
    (extractionExpPolynomial p x) (fun q => fixedMarkedTaylorMonomial P p s q x) (Complex.I*w) n
    (fun i _hi => extractionExpPolynomial_actual_tilt_jets p x w S B β hS hB hSr hBr hvar hβ hβ0 hfac i)
    (fun i _hi => gaussian_fixed_marked_taylor_monomial_jets P p s x w Γ hΓ hΓr i)

end WP.HigherOrder.V5
