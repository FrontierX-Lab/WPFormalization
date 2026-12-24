import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SignedTrace
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpFirstMomentScalars
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open CriticalCountProof CriticalMeanProof DetectorProof MeasureTheory Polynomial Real Set Filter

/-- Uniform reciprocal-genus sample bound for the original orbital expectation.
Only the fixed bump tests, actual geometric trace, and the positive base test's
order-zero expansion error enter. The detector's polynomial-transfer data are
unnecessary for this coefficient argument. -/
theorem original_orbital_reciprocal_sample_budget {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : SourceBundle A.ambient A.complete_domain) (Wsrc : ClassicalWPSource Bsrc)
    (b : HuangBump) (L B₀ : ℝ) (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g n Q : ℕ, 3 ≤ g → 1 ≤ n → 1 ≤ Q → n * Q ^ 2 ≤ g →
      |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
        huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) →
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
        |huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) /
          (g : ℝ)| ≤ C * huangPolynomialNorm b p := by
  obtain ⟨I, J, _, hI, hJ, _, hbounds⟩ := deterministic_trace_scalars b L hL ⟨B₀, hB₀, hTests⟩
  let C := 1 + 6 * huangMultiplierA b + 2 * (6 * Real.pi * I + J)
  have h₁ : 0 ≤ 6 * huangMultiplierA b := by linarith
  have h₂ : 0 ≤ 6 * Real.pi * I + J := by positivity
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro g n Q hg hn hQ hgrow hbase p hdeg
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  let := positive_cusps_probability G g n hs hn
  let ν := wpProbability G g n
  let E (q : Polynomial ℝ) := huangOrbitalExpectation G H g n
    (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L)
  let Z := huangPolynomialNorm b p
  let M := 6 * Real.pi * I + J
  let D := surfaceArea g n - (n : ℝ) / truncationHeight L Q
  let f (q : Polynomial ℝ) (X : G.Moduli g n (fun _ => 0)) :=
    huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L)
  let T (q : Polynomial ℝ) (X : G.Moduli g n (fun _ => 0)) :=
    actualTrace A Bsrc Wsrc g n hs X b Q q L
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hGrow : (n : ℝ) * (Q : ℝ) ^ 2 ≤ g := by exact_mod_cast hgrow
  have hng : (n : ℝ) ≤ g := (le_mul_of_one_le_right hn₀ (one_le_pow₀ hQ₁)).trans hGrow
  have hZ : 0 ≤ Z := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hArea := removed_area_source_bound g n hg (truncationHeight L Q) (truncationHeight_ge_one L Q hL₀)
  have hD₀ : 0 ≤ D := hArea.1
  have hD : D ≤ 6 * Real.pi * g := hArea.2.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hng (show 0 ≤ 2 * Real.pi by positivity)])
  have hEq (q : Polynomial ℝ) (hq : (Polynomial.X * q).natDegree ≤ Q)
      (X : G.Moduli g n (fun _ => 0)) :
      T q X = D * identityTerm b q + (n : ℝ) * parabolicTerm b q L Q + f q X :=
    WP.V5.AmbientSpectral.actual_original_geometric_trace A.ambient Bsrc Wsrc g n hs X b L B₀
      hL₀ hB₀ hTests Q q hq
  have hIntegrable (q : Polynomial ℝ) (hq : (Polynomial.X * q).natDegree ≤ Q) : Integrable (f q) ν :=
    A.orbital_integrable g n hg _ _ _ (polynomial_test_admissible b L B₀ hL₀ hB₀ hTests _ Q hq)
  have hBaseDegree : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hT₁ : Integrable (T 1) ν :=
    ((integrable_const _).add (hIntegrable 1 hBaseDegree)).congr
      (Eventually.of_forall (fun X => (hEq 1 hBaseDegree X).symm))
  have hIntEq : (∫ X, T 1 X ∂ν) = D * identityTerm b 1 + (n : ℝ) * parabolicTerm b 1 L Q + E 1 := by
    simp_rw [hEq 1 hBaseDegree]
    rw [integral_add (integrable_const _) (hIntegrable 1 hBaseDegree), integral_const,
      probReal_univ, one_smul]
    rfl
  have hBaseOrb : E 1 ≤ (1 + 6 * huangMultiplierA b) * g := by
    have hK := (mul_le_mul_of_nonneg_right hQ₁ hL₀)
    simp only [one_mul] at hK
    have hTest := hTests 1 le_rfl
    simp only [Nat.cast_one, one_mul] at hTest
    have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
      L ((Q : ℝ) * L) hK hTest.2.2.2.2.2
    have hX : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) = huangConvolutionTest b 1 := by
      simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
    change huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)))
      ((Q : ℝ) * L) ≤ _
    rw [hX, ← hcut]
    have hLead := (le_abs_self _).trans (leading_base_bound b)
    have hA : 0 ≤ 6 * huangMultiplierA b := by nlinarith
    nlinarith [(abs_le.mp hbase).2, mul_le_mul_of_nonneg_left hg₁ hA]
  have hDet (q : Polynomial ℝ) (hq : (Polynomial.X * q).natDegree ≤ Q) :
      |D * identityTerm b q| + |(n : ℝ) * parabolicTerm b q L Q| ≤
        M * (g : ℝ) * realPolynomialNorm q := by
    have hb := hbounds Q q hQ hq
    have hN : 0 ≤ realPolynomialNorm q := by
      have hzero : |q.eval 0| ≤ realPolynomialNorm q := by
        unfold realPolynomialNorm
        apply le_csSup
        · exact ((isCompact_Icc.image (continuous_abs.comp q.continuous)).bddAbove)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact (abs_nonneg _).trans hzero
    rw [abs_mul, abs_of_nonneg hD₀, abs_mul, abs_of_nonneg hn₀]
    have hI' := mul_le_mul hD hb.1 (abs_nonneg _) (by positivity : 0 ≤ 6 * Real.pi * g)
    have hJ' := mul_le_mul_of_nonneg_left hb.2.1 hn₀
    have hN' := mul_nonneg hJ hN
    nlinarith only [hI', hJ', mul_le_mul_of_nonneg_right hGrow hN']
  have hTIntegral : (∫ X, T 1 X ∂ν) ≤ (M + (1 + 6 * huangMultiplierA b)) * g := by
    have hdet := hDet 1 hBaseDegree
    rw [realPolynomialNorm_one, mul_one] at hdet
    rw [hIntEq]
    nlinarith only [hdet, hBaseOrb, le_abs_self (D * identityTerm b 1),
      le_abs_self ((n : ℝ) * parabolicTerm b 1 L Q)]
  have hPoint (X : G.Moduli g n (fun _ => 0)) : |f p X| ≤ Z * T 1 X + M * g * Z := by
    have hY := truncationHeight_ge_one L Q hL₀
    obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
    have hDom := WP.V5.AmbientSpectral.actual_huang_polynomial_trace_domination_of_full A.ambient
      Bsrc Wsrc g n hs X hn b L Q p hY basis (fun q _ =>
        WP.V5.AmbientSpectral.actualHuangPolynomial_hasSum_signed_full_diagonal A.ambient Bsrc Wsrc
          g n hs X hn b q L Q hL₀ basis)
    have hdom : |T p X| ≤ Z * T 1 X := by
      simpa only [T, Z, WP.V5.AmbientSpectral.actualTrace_legacy] using hDom.2
    have hdet := (hDet p hdeg).trans (mul_le_mul_of_nonneg_left
      (realPolynomialNorm_le_actual b p ha.le) (by positivity : 0 ≤ M * g))
    have hf : f p X = T p X - D * identityTerm b p - (n : ℝ) * parabolicTerm b p L Q := by
      linarith [hEq p hdeg X]
    rw [hf]
    have habs := abs_sub (T p X - D * identityTerm b p) ((n : ℝ) * parabolicTerm b p L Q)
    linarith only [habs, abs_sub (T p X) (D * identityTerm b p), hdom, hdet]
  have hIntegrated := integral_mono (hIntegrable p hdeg).abs
    ((hT₁.const_mul Z).add (integrable_const (M * g * Z))) hPoint
  change (∫ X, |f p X| ∂ν) ≤ ∫ X, Z * T 1 X + M * (g : ℝ) * Z ∂ν at hIntegrated
  rw [integral_add (hT₁.const_mul Z) (integrable_const (M * g * Z)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hIntegrated
  have hAbs : |E p| ≤ C * Z * g := by
    calc
      _ ≤ ∫ X, |f p X| ∂ν := abs_integral_le_integral_abs
      _ ≤ Z * (∫ X, T 1 X ∂ν) + M * g * Z := hIntegrated
      _ ≤ _ := by
        dsimp only [C, M]
        dsimp only [M] at hTIntegral
        nlinarith only [mul_le_mul_of_nonneg_left hTIntegral hZ]
  change |E p / (g : ℝ)| ≤ C * Z
  rw [abs_div, abs_of_pos hg₀]
  exact (div_le_iff₀ hg₀).mpr hAbs

end WP.V5.Spectral.SharpFirstMoment
