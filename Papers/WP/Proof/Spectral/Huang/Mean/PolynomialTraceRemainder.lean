import Papers.WP.Proof.Spectral.Huang.Mean.TraceApproximationScalars

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource CriticalCountProof DetectorProof
open Set MeasureTheory Real Polynomial

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- Own exact-cancellation estimate for the expected polynomial trace, with
its actual canonical first coefficient and literal constant-removal correction.
There is no critical genus estimate among the premises of this generic bridge. -/
theorem polynomial_trace_remainder_budget_flat (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ K : ℝ,1≤K ∧ ∀ (ξ : ℝ → ℝ),(∀ x ∈ Icc 0 (1:ℝ), ξ x=0) →
      ∀ (g n Q : ℕ) (hg : 3≤g) (_hn : 1≤n) (_hQ : 1≤Q),
        IsProbabilityMeasure (wpProbability G g n) →
        ∀ (p : Polynomial ℝ) (δ Z : ℝ),0≤δ →
          (Polynomial.X*p).natDegree≤Q → HuangPolynomialBound b p Z →
          (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
          |(∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length
              ∂wpProbability G g n)-
            firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))/(g:ℝ)| ≤
            K*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*δ+huangPolynomialRemainder G H A b g n Q p d.length+
            (huangMultiplierA b*Z)*((n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := by
  obtain ⟨I,J,M,hI,hJ,hM,hbounds⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let K := (6*Real.pi+1)*I+J+M+1
  refine ⟨K,?_,?_⟩
  · dsimp [K]
    nlinarith [mul_nonneg (show (0:ℝ)≤6*Real.pi+1 by positivity) hI]
  intro ξ hξ g n Q hg hn hQ hprob p δ Z hδ hdeg hp ha
  let := hprob
  let D : ℝ := (g:ℝ)+(n:ℝ)*(Q:ℝ)^2
  let a := huangMultiplierA b
  let f := huangPolynomialTest b (Polynomial.X*p)
  let corr := (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)
  have hD := ambient_degree_budget g n Q hg hQ
  have hD0 : 0≤D := by dsimp [D];positivity
  have hD1 : 1≤D := hD.1
  have hn0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have ha0 : 0≤a := by dsimp [a];linarith [d.multiplier_gt_one]
  have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
  have hcorr : 0≤corr := by dsimp [corr];exact div_nonneg hn0 (mul_pos (surfaceArea_pos g n hg) (by linarith)).le
  have hnorm := realPolynomialNorm_le_approx_flat b d.multiplier_gt_one.le ξ hξ p δ ha
  have hb := hbounds Q p hQ hdeg
  have hi0 : |identityTerm b p|≤I*δ := hb.1.trans (mul_le_mul_of_nonneg_left hnorm hI)
  have hp0 : |parabolicTerm b p d.length Q|≤J*(Q:ℝ)^2*δ :=
    hb.2.1.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hm0 : |huangLeadingOrbital f-(Polynomial.X*p).eval a|≤M*δ :=
    hb.2.2.trans (mul_le_mul_of_nonneg_left hnorm hM)
  have harea := removed_area_budget g n Q hg hQ _ hY
  have hi : |(surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p|≤
      ((6*Real.pi+1)*I)*D*δ := by
    rw [abs_mul]
    calc
      _ ≤ ((6*Real.pi+1)*D)*(I*δ) := mul_le_mul harea hi0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp' : |(n:ℝ)*parabolicTerm b p d.length Q|≤J*D*δ := by
    rw [abs_mul,abs_of_nonneg hn0]
    calc
      _ ≤ (n:ℝ)*(J*(Q:ℝ)^2*δ) := mul_le_mul_of_nonneg_left hp0 hn0
      _ = (J*δ)*((n:ℝ)*(Q:ℝ)^2) := by ring
      _ ≤ (J*δ)*D := mul_le_mul_of_nonneg_left hD.2.1 (mul_nonneg hJ hδ)
      _ = _ := by ring
  have hm : |huangLeadingOrbital f-(Polynomial.X*p).eval a|≤M*D*δ := by
    calc
      _ ≤ M*δ := hm0
      _ ≤ D*(M*δ) := le_mul_of_one_le_left (mul_nonneg hM hδ) hD1
      _ = _ := by ring
  have hpa : |p.eval a|≤Z := hp.2 a ⟨ha0,le_rfl⟩
  have hc : |corr*(Polynomial.X*p).eval a|≤(a*Z)*corr := by
    rw [abs_mul,abs_of_nonneg hcorr,Polynomial.eval_mul,Polynomial.eval_X,
      abs_mul,abs_of_nonneg ha0]
    calc
      _ ≤ corr*(a*Z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpa ha0) hcorr
      _ = _ := mul_comm _ _
  have he := (trace_integrable_and_expectation G H A B W b d g n Q hg hn hQ p hdeg).2
  rw [he]
  have ht := cancellation_triangle
    ((surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p)
    ((n:ℝ)*parabolicTerm b p d.length Q) (huangLeadingOrbital f)
    (firstCorrection G H A n f/(g:ℝ))
    (huangOrbitalExpectation G H g n f ((Q:ℝ)*d.length)) ((Polynomial.X*p).eval a) corr
  have hr : |huangOrbitalExpectation G H g n f ((Q:ℝ)*d.length)-huangLeadingOrbital f-
      firstCorrection G H A n f/(g:ℝ)|=huangPolynomialRemainder G H A b g n Q p d.length := rfl
  rw [hr] at ht
  change |(surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
    (n:ℝ)*parabolicTerm b p d.length Q+huangOrbitalExpectation G H g n f ((Q:ℝ)*d.length)-
    (1-corr)*(Polynomial.X*p).eval a-firstCorrection G H A n f/(g:ℝ)|≤_
  calc
    _ ≤ _ := ht
    _ ≤ (((6*Real.pi+1)*I)+J+M)*D*δ+huangPolynomialRemainder G H A b g n Q p d.length+
        (a*Z)*corr := by linarith
    _ ≤ _ := by dsimp only [K,D,a,corr];nlinarith

/-- Compact exceptional case of the same original polynomial budget. -/
theorem polynomial_trace_remainder_budget (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ K : ℝ,1≤K ∧ ∀ (ξ : ℝ → ℝ),ExceptionalTest ξ →
      ∀ (g n Q : ℕ) (hg : 3≤g) (_hn : 1≤n) (_hQ : 1≤Q),
        IsProbabilityMeasure (wpProbability G g n) →
        ∀ (p : Polynomial ℝ) (δ Z : ℝ),0≤δ →
          (Polynomial.X*p).natDegree≤Q → HuangPolynomialBound b p Z →
          (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
          |(∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length
              ∂wpProbability G g n)-
            firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))/(g:ℝ)| ≤
            K*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*δ+huangPolynomialRemainder G H A b g n Q p d.length+
            (huangMultiplierA b*Z)*((n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := by
  obtain ⟨K,hK,h⟩ := polynomial_trace_remainder_budget_flat G H A B W b d
  exact ⟨K,hK,fun ξ hξ => h ξ (fun x hx => exceptionalTest_zero_below_one ξ hξ x hx.2)⟩

end WP.V5.Spectral.CriticalMeanProof
