import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalData

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial Finset Real

/-- The source index convention: omega_1=Omega and omega_i=kappa_(i-1)
for i≥2. The unused value at i=0 has no asserted interpretation. -/
def omegaCoefficient (κ : HuangCoefficients) (n : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i=1 then huangLeadingOrbital f else κ (i-1) n f

lemma shifted_coefficient_series (κ : HuangCoefficients) (n Q : ℕ) (f : HuangTestSpace) (x : ℝ) :
    (∑ i∈Icc 1 (Q+1),omegaCoefficient κ n f i/x^i)=
      (huangLeadingOrbital f+∑ j∈Icc 1 Q,κ j n f/x^j)/x := by
  have hreindex : (∑ j∈range (Q+1),orbitalSeriesCoefficient κ n j f/x^(j+1))=
      ∑ i∈Icc 1 (Q+1),omegaCoefficient κ n f i/x^i := by
    apply sum_bij (fun j _=>j+1)
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_Icc]
      omega
    · intro j hj k hk h
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      refine ⟨i-1,?_,?_⟩
      · simp only [mem_range];omega
      · omega
    · intro j _
      by_cases hj : j=0
      · subst j;simp [orbitalSeriesCoefficient,omegaCoefficient]
      · have hj1 : j+1≠1 := by omega
        simp only [orbitalSeriesCoefficient,omegaCoefficient,ite_eq_right hj,
          ite_eq_right hj1,Nat.add_sub_cancel]
  rw [←hreindex,←orbital_series_sum κ n Q f x,sum_div]
  apply sum_congr rfl
  intro j _
  rw [pow_succ,div_mul_eq_div_div]

lemma scaled_error_eq_raw_div {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (κ : HuangCoefficients) (g n Q : ℕ) (hg : 0<g) (f : HuangTestSpace) (T : ℝ) :
    |huangOrbitalExpectation G H g n f T/(g:ℝ)-
      ∑ i∈Icc 1 (Q+1),omegaCoefficient κ n f i/(g:ℝ)^i|=
      huangOrbitalRemainder G H κ g n Q f T/(g:ℝ) := by
  have hgp : (0:ℝ)<g := by exact_mod_cast hg
  rw [shifted_coefficient_series,←sub_div,abs_div,abs_of_pos hgp]
  unfold huangOrbitalRemainder
  congr 2
  ring

end WP.V5.Spectral.ZeroCuspTransfer
