import Papers.WP.Proof.Spectral.Huang.Detector.ActualTraceExpectation
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds
import Papers.WP.Proof.Spectral.Huang.Classical.SmoothCompressionClassical

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource CriticalCountProof DetectorProof
open Set MeasureTheory Real Polynomial

lemma realPolynomialNorm_one : realPolynomialNorm (1 : Polynomial ℝ)=1 := by
  unfold realPolynomialNorm
  simp only [Polynomial.eval_one,abs_one]
  rw [(Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)).image_const,csSup_singleton]

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- The actual full trace, with the same fixed cutoff and polynomial as the
already proved constant-removed identity. No trace field is introduced. -/
theorem full_trace_integrable_expectation (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q)
    [IsProbabilityMeasure (wpProbability G g n)] (p : Polynomial ℝ)
    (hdeg : (Polynomial.X*p).natDegree≤Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length)
      (wpProbability G g n) ∧
    (∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length ∂wpProbability G g n) =
      (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
      (n:ℝ)*parabolicTerm b p d.length Q+
      huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*d.length) := by
  have h := trace_integrable_and_expectation G H A B W b d g n Q hg hn hQ p hdeg
  let c := (1-(n:ℝ)/(surfaceArea g n*truncationHeight d.length Q))*
    (Polynomial.X*p).eval (huangMultiplierA b)
  have hc : Integrable (fun _ : G.Moduli g n (fun _=>0) => c) (wpProbability G g n) := integrable_const c
  have he : (fun X => actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length) =
      (fun X => actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length+c) := by
    funext X
    dsimp only [actualRemovedTrace,c]
    ring
  rw [he]
  refine ⟨h.1.add hc,?_⟩
  rw [integral_add h.1 hc,h.2]
  simp only [integral_const,probReal_univ,one_smul]
  dsimp only [c]
  ring

/-- A sufficient first-moment budget using the already available Q²
parabolic estimate. This intermediate is weaker than the source's sharp
linear-Q bound, but its critical-mean consequence is unchanged and no new
classical first-moment aggregate is assumed. -/
theorem first_trace_expectation_budget (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ C : ℝ, 1≤C ∧ ∀ (g n Q : ℕ) (hg : 3≤g) (_hn : 1≤n) (_hQ : 1≤Q),
      IsProbabilityMeasure (wpProbability G g n) →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
        (huangConvolutionTest b 1) d.length≤(g:ℝ) →
      (∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) ≤
        C*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
  obtain ⟨I,J,M,hI,hJ,_hM,hbounds⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let v := |huangLeadingOrbital (huangConvolutionTest b 1)|
  let C := (6*Real.pi+1)*I+J+v+1
  refine ⟨C,?_,?_⟩
  · dsimp [C,v]
    nlinarith [abs_nonneg (huangLeadingOrbital (huangConvolutionTest b 1)),
      mul_nonneg (show (0:ℝ)≤6*Real.pi+1 by positivity) hI]
  intro g n Q hg hn hQ hprob hbase
  let := hprob
  have hdegree : (Polynomial.X*(1:Polynomial ℝ)).natDegree≤Q := by simpa using hQ
  have he := (full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ 1 hdegree).2
  have hb := hbounds Q 1 hQ hdegree
  rw [realPolynomialNorm_one,mul_one,mul_one] at hb
  have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
  have harea := removed_area_budget g n Q hg hQ _ hY
  have hbudget := ambient_degree_budget g n Q hg hQ
  have hn0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have hQL : d.length≤(Q:ℝ)*d.length := by
    have hQR : (1:ℝ)≤Q := by exact_mod_cast hQ
    calc
      _ = 1*d.length := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hQR (by linarith [d.length_ge_one])
  have ht := d.convolution_tests 1 (by omega)
  simp only [Nat.cast_one,one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    d.length ((Q:ℝ)*d.length) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X*(1:Polynomial ℝ))=huangConvolutionTest b 1 := by
    simpa only [mul_one,pow_one] using polynomialTest_X_pow b 1
  have hb0 : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length-
      huangLeadingOrbital (huangConvolutionTest b 1)|≤(g:ℝ) := by
    simpa [huangOrbitalRemainder] using hbase
  have horb : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X*(1:Polynomial ℝ))) ((Q:ℝ)*d.length)≤v+(g:ℝ) := by
    rw [hf,←hcut]
    have hv : huangLeadingOrbital (huangConvolutionTest b 1)≤v := le_abs_self _
    linarith [(abs_le.mp hb0).2]
  have hi : (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b 1≤
      ((6*Real.pi+1)*I)*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
    calc
      _ ≤ |surfaceArea g n-(n:ℝ)/truncationHeight d.length Q| * |identityTerm b 1| := by
        rw [←abs_mul]
        exact le_abs_self _
      _ ≤ ((6*Real.pi+1)*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2))*I :=
        mul_le_mul harea hb.1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : (n:ℝ)*parabolicTerm b 1 d.length Q≤J*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
    calc
      _ ≤ (n:ℝ)*|parabolicTerm b 1 d.length Q| := mul_le_mul_of_nonneg_left (le_abs_self _) hn0
      _ ≤ (n:ℝ)*(J*(Q:ℝ)^2) := mul_le_mul_of_nonneg_left hb.2.1 hn0
      _ = J*((n:ℝ)*(Q:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget.2.1 hJ
  have hv0 : 0≤v := abs_nonneg _
  have hv : v+(g:ℝ)≤(v+1)*((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) := by
    have hh := mul_le_mul_of_nonneg_left hbudget.1 hv0
    nlinarith [hbudget.2.2.2]
  rw [he]
  dsimp only [C]
  nlinarith

end WP.V5.Spectral.CriticalMeanProof
