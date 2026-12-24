import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelIdentityBound
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicBound
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds
import Papers.WP.Proof.Spectral.Huang.FirstMoment.PrimitiveBounds
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureLinearBound
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear
import Papers.WP.Proof.Spectral.Huang.WeakNativeTrace

/-! The orbital sample bound on odd cusp counts, with no chosen cusp atlas. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.SharpFirstMoment
open WP.External CriticalCountProof DetectorProof MeasureTheory Polynomial Real

private theorem uniform_trace_terms (b : HuangBump) (L B₀ : ℝ)
    (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀) (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g n Q c : ℕ, 3 ≤ g → n ≤ g → 1 ≤ Q → c ≤ 2 * g + n →
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
        |(surfaceArea g n - (c : ℝ) / truncationHeight L Q) * identityTerm b p +
          (c : ℝ) * parabolicTerm b p L Q| ≤
            M * g * (Q : ℝ)^2 * huangPolynomialNorm b p := by
  obtain ⟨I, hI, hIdentity⟩ := ActualTraceDeterministic.original_abel_identity_bound b
  obtain ⟨J, _, hJ, _, hPara, _⟩ :=
    ActualTraceDeterministic.original_parabolic_trace_bounds b L B₀ hL hB₀ hTests
  refine ⟨(6 * π + 3) * I + 3 * J, by positivity, ?_⟩
  intro g n Q c hg hn hQ hc p hdeg
  have hY := truncationHeight_ge_one L Q (zero_le_one.trans hL)
  have hc₃ : (c : ℝ) ≤ 3 * g := by exact_mod_cast (show c ≤ 3 * g by omega)
  have hQ₂ : 1 ≤ (Q : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hQ)
  have harea : surfaceArea g n ≤ 6 * π * g := by
    unfold surfaceArea
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) pi_pos.le, pi_pos]
  have hd : |surfaceArea g n - (c : ℝ) / truncationHeight L Q| ≤ (6 * π + 3) * g := by
    have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) c) hY
    have hy := zero_lt_one.trans_le hY
    apply (abs_sub _ _).trans
    rw [abs_of_pos (surfaceArea_pos g n hg), abs_of_nonneg (by positivity : 0 ≤
      (c : ℝ) / truncationHeight L Q)]
    linarith
  have hnorm := realPolynomialNorm_le_actual b p ha.le
  have hN := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  apply (abs_add_le _ _).trans
  have hcabs : |(c : ℝ)| = (c : ℝ) := abs_of_nonneg (Nat.cast_nonneg c)
  rw [abs_mul, abs_mul, hcabs]
  calc
    _ ≤ (6 * π + 3) * g * (I * huangPolynomialNorm b p) +
        3 * g * (J * (Q : ℝ)^2 * huangPolynomialNorm b p) := by
      apply add_le_add
      · exact mul_le_mul hd ((hIdentity p).trans (mul_le_mul_of_nonneg_left hnorm hI))
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul hc₃ ((hPara Q p hQ hdeg).trans
          (mul_le_mul_of_nonneg_left hnorm (by positivity))) (abs_nonneg _) (by positivity)
    _ ≤ (6 * π + 3) * g * (I * huangPolynomialNorm b p) * (Q : ℝ)^2 +
        3 * g * (J * (Q : ℝ)^2 * huangPolynomialNorm b p) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hQ₂) le_rfl
    _ = _ := by ring

/-- Eliminate the surface-dependent cusp count before taking the integral. -/
private lemma discard_trace_terms {Z D u v e f : ℝ} (hz : 0 ≤ Z)
    (hdom : |e + u| ≤ Z * (f + v)) (hp : |e| ≤ D * Z) (h1 : |f| ≤ D) :
    |u| ≤ Z * v + 2 * D * Z := by
  have hu := abs_sub (e + u) e
  rw [add_sub_cancel_left] at hu
  linarith only [hu, hdom, hp, mul_le_mul_of_nonneg_left ((le_abs_self f).trans h1) hz]

theorem weak_orbital_reciprocal_sample_budget {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (b : HuangBump) (L B₀ : ℝ) (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g n Q : ℕ, 3 ≤ g → Odd n → 1 ≤ Q → n * Q ^ 2 ≤ g →
      |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
        huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) →
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
        |huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) /
          (g : ℝ)| ≤ C * (Q : ℝ)^2 * huangPolynomialNorm b p := by
  obtain ⟨M, hM, hBound⟩ := uniform_trace_terms b L B₀ hL hB₀ ha hTests
  let C := 1 + 6 * huangMultiplierA b + 2 * M
  refine ⟨C, by unfold C; linarith, ?_⟩
  intro g n Q hg hn hQ hgrow hbase p hdeg
  let := positive_cusps_probability G g n (by unfold WP.Stable; omega) (by
    obtain ⟨k, hk⟩ := hn
    omega)
  let ν := wpProbability G g n
  let E (q : Polynomial ℝ) := huangOrbitalExpectation G H g n
    (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L)
  let Z := huangPolynomialNorm b p
  let D := M * g * (Q : ℝ)^2
  let f (q : Polynomial ℝ) (X : G.Moduli g n (fun _ => 0)) :=
    huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * q)) ((Q : ℝ) * L)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hng : n ≤ g := (Nat.le_mul_of_pos_right _ (by positivity : 0 < Q ^ 2)).trans hgrow
  have hZ : 0 ≤ Z := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  have hIntegrable (q : Polynomial ℝ) (hq : (Polynomial.X * q).natDegree ≤ Q) :
      Integrable (f q) ν :=
    A.orbital_integrable g n hg _ _ _ (polynomial_test_admissible b L B₀ hL₀ hB₀ hTests _ Q hq)
  have hBaseDegree : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hBaseOrb : E 1 ≤ (1 + 6 * huangMultiplierA b) * g := by
    have hK := mul_le_mul_of_nonneg_right hQ₁ hL₀
    simp only [one_mul] at hK
    have hTest := hTests 1 le_rfl
    simp only [Nat.cast_one, one_mul] at hTest
    have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
      L ((Q : ℝ) * L) hK hTest.2.2.2.2.2
    have hX : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) =
        huangConvolutionTest b 1 := by
      simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
    unfold E
    rw [hX, ← hcut]
    have hLead := LeadingMeasure.original_huang_leading_linear_bound b
    rw [show huangPolynomialTest b Polynomial.X = huangConvolutionTest b 1 by
      simpa only [pow_one] using polynomialTest_X_pow b 1] at hLead
    have hA : 0 ≤ 6 * huangMultiplierA b := by linarith
    linarith [mul_le_mul_of_nonneg_left hg₁ hA, (abs_le.mp hbase).2, (abs_le.mp hLead).2]
  have hPoint (X : G.Moduli g n (fun _ => 0)) : |f p X| ≤ Z * f 1 X + 2 * D * Z := by
    obtain ⟨c, _, hc, hdom⟩ := weak_orbital_domination G H A b L B₀ hL hB₀ ha hTests
      g n Q hg hn hQ X
    have h1 := hBound g n Q c hg hng hQ hc 1 hBaseDegree
    have hN₁ : huangPolynomialNorm b 1 ≤ 1 :=
      huangPolynomialNorm_le b 1 1 (by linarith) ⟨zero_le_one, by simp⟩
    apply discard_trace_terms hZ (hdom p hdeg) (hBound g n Q c hg hng hQ hc p hdeg)
    exact h1.trans (mul_le_of_le_one_right (by positivity) hN₁)
  have hInt := integral_mono (hIntegrable p hdeg).abs
    (((hIntegrable 1 hBaseDegree).const_mul Z).add (integrable_const (2 * D * Z))) hPoint
  change (∫ X, |f p X| ∂ν) ≤ ∫ X, Z * f 1 X + 2 * D * Z ∂ν at hInt
  rw [integral_add ((hIntegrable 1 hBaseDegree).const_mul Z) (integrable_const (2 * D * Z)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hInt
  have hAbs : |E p| ≤ Z * E 1 + 2 * D * Z := abs_integral_le_integral_abs.trans hInt
  change |E p / (g : ℝ)| ≤ C * (Q : ℝ)^2 * Z
  rw [abs_div, abs_of_pos hg₀]
  apply (div_le_iff₀ hg₀).mpr
  refine hAbs.trans ?_
  have hBase : 0 ≤ (1 + 6 * huangMultiplierA b) * g :=
    mul_nonneg (by linarith) (by positivity)
  have hb := hBaseOrb.trans (le_mul_of_one_le_right hBase (one_le_pow₀ hQ₁ (n := 2)))
  exact (add_le_add (mul_le_mul_of_nonneg_left hb hZ) le_rfl).trans_eq (by unfold C D; ring)

end WP.V5.Spectral.SharpFirstMoment
