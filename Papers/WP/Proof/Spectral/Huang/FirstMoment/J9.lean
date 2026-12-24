import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpActualFirstMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests

/-! Appendix J, Lemma J.9. The cutoff and the scalar constants are uniform in
the geometry and in the full finite-parameter range. Only the convolution tests
are needed from the bump. The proof uses the actual signed diagonal, the geometric
trace identity and the normalized WP law. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SharpFirstMoment.Paper
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
  MeasureTheory Polynomial Real Set

structure TestFacts (b : HuangBump) where
  length : ℝ
  bound : ℝ
  length_ge_one : 1 ≤ length
  bound_nonneg : 0 ≤ bound
  multiplier_gt_one : 1 < huangMultiplierA b
  convolution_tests : ∀ j : ℕ, 1 ≤ j →
    HuangTest (huangConvolutionTest b j) ((j : ℝ) * length) bound

/-- The finite-parameter estimates at a fixed support radius. The polynomial in
the paper is `X * p`, so its constant term vanishes. -/
def PaperFirstMoment {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (L : ℝ) (I J bf : ℝ) : Prop :=
  0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ bf ∧
  (∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
    |identityTerm b p| ≤ I * realPolynomialNorm p ∧
    |parabolicTerm b p L Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p) ∧
  (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ)) ∧
  ∀ (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (g n Q : ℕ) (hg : 3 ≤ g) (_hn : 1 ≤ n), n ≤ g → 1 ≤ Q →
    |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) →
    (Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
    ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
      Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p L)
        (wpProbability G g n) ∧
      Integrable (fun X => huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * L)) (wpProbability G g n) ∧
      (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * L)| ∂wpProbability G g n) ≤ huangPolynomialNorm b p *
        (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
          (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I + (n : ℝ) * J * (Q : ℝ) ^ 2)

section
open scoped CStarAlgebra ENNReal InnerProductSpace
private theorem trace_domination {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (b : HuangBump) (d : TestFacts b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (_hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (_hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length ∧
      |actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length| ≤
        huangPolynomialNorm b p *
          actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length := by
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hL : 0 ≤ d.length := zero_le_one.trans d.length_ge_one
  let hY := truncationHeight_ge_one d.length Q hL
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hDom := WP.V5.AmbientSpectral.actual_huang_polynomial_trace_domination_of_full A.ambient
    B W g n hs X hn b d.length Q p hY basis (fun q _ =>
      WP.V5.AmbientSpectral.actualHuangPolynomial_hasSum_signed_full_diagonal A.ambient B W
        g n hs X hn b q d.length Q hL basis)
  simpa only [WP.V5.AmbientSpectral.actualTrace_legacy] using hDom

end

section
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

private theorem trace_identity (b : HuangBump) (d : TestFacts b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (_hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length =
      (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p d.length Q +
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * d.length) := by
  rw [show actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length =
      WP.V5.AmbientSpectral.geometricCutoffTrace A.ambient B W g n
        (by unfold WP.Stable; omega) X b Q p d.length from rfl,
    WP.V5.AmbientSpectral.actual_original_geometric_trace A.ambient B W g n
      (by unfold WP.Stable; omega) X b d.length d.bound (zero_le_one.trans d.length_ge_one)
        d.bound_nonneg d.convolution_tests Q p hdeg]

private theorem trace_expectation (b : HuangBump) (d : TestFacts b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)] (p : Polynomial ℝ)
    (hdeg : (Polynomial.X * p).natDegree ≤ Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length
      ∂wpProbability G g n) =
      (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p d.length Q +
      huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * d.length) := by
  let f := huangPolynomialTest b (Polynomial.X * p)
  have ht := polynomial_test_admissible b d.length d.bound (zero_le_one.trans d.length_ge_one)
    d.bound_nonneg d.convolution_tests (Polynomial.X * p) Q hdeg
  have ho := A.orbital_integrable g n hg f ((Q : ℝ) * d.length) _ ht
  simp_rw [trace_identity G H A B W b d g n Q hg hn hQ p hdeg]
  refine ⟨(integrable_const _).add ho, ?_⟩
  rw [integral_add (integrable_const _) ho, integral_const, probReal_univ, one_smul]
  rfl

private theorem trace_base_bound (b : HuangBump) (d : TestFacts b)
    (I bf : ℝ) (hI : 0 ≤ I) (hbf : 0 ≤ bf)
    (hid : |identityTerm b 1| ≤ I)
    (hpar : ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 d.length Q| ≤ bf * (Q : ℝ))
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hng : n ≤ g) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ)) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) := by
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hfull := trace_expectation G H A B W b d g n Q hg hn hQ 1 hdeg
  refine ⟨hfull.1, ?_⟩
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hngR : (n : ℝ) ≤ g := by exact_mod_cast hng
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hL0 := zero_le_one.trans d.length_ge_one
  have hY := truncationHeight_ge_one d.length Q hL0
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q) hY
  have harea6 : surfaceArea g n - (n : ℝ) / truncationHeight d.length Q ≤
      6 * Real.pi * (g : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hngR (by positivity : 0 ≤ 2 * Real.pi)]
  have hi : (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b 1 ≤
      6 * Real.pi * (g : ℝ) * I := by
    calc
      _ ≤ |surfaceArea g n - (n : ℝ) / truncationHeight d.length Q| * |identityTerm b 1| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (6 * Real.pi * (g : ℝ)) * I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul harea6 hid (abs_nonneg _) (by positivity)
  have hp : (n : ℝ) * parabolicTerm b 1 d.length Q ≤ (n : ℝ) * bf * Q := by
    have hh := (le_abs_self (parabolicTerm b 1 d.length Q)).trans (hpar Q hQ)
    nlinarith [mul_le_mul_of_nonneg_left hh hn0]
  have hQL : d.length ≤ (Q : ℝ) * d.length := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact le_mul_of_one_le_left hL0 hQ1
  have ht := d.convolution_tests 1 (by omega)
  simp only [Nat.cast_one, one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    d.length ((Q : ℝ) * d.length) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) =
      huangConvolutionTest b 1 := by
    simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
  have horb : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))) ((Q : ℝ) * d.length) ≤
      6 * huangMultiplierA b + (g : ℝ) := by
    rw [hf, ← hcut]
    linarith [(abs_le.mp hbase).2,
      (le_abs_self (huangLeadingOrbital (huangConvolutionTest b 1))).trans
      (leading_base_bound b)]
  let T := (g : ℝ) + (n : ℝ) * Q
  have hb := linear_degree_budget g n Q hg hQ
  have ha0 : 0 ≤ huangMultiplierA b := by linarith [d.multiplier_gt_one]
  have h1 : 6 * Real.pi * (g : ℝ) * I ≤ (6 * Real.pi * I) * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.1 (by positivity : 0 ≤ 6 * Real.pi * I)]
  have h2 : (n : ℝ) * bf * Q ≤ bf * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2 hbf]
  have h3 : 6 * huangMultiplierA b ≤ (6 * huangMultiplierA b) * T := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 6 * huangMultiplierA b by positivity))
  rw [hfull.2]
  dsimp only [firstMomentConstant]
  change _ ≤ (1 + 6 * huangMultiplierA b + 6 * Real.pi * I + bf) * T
  nlinarith [hb.2.1]

private theorem absolute_bound (b : HuangBump) (d : TestFacts b)
    (I J bf : ℝ) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hbounds : ∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
      |identityTerm b p| ≤ I * realPolynomialNorm p ∧
      |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hfirst : Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega)
      X b Q 1 d.length) (wpProbability G g n) ∧
      (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length
        ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q))
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length)
      (wpProbability G g n) ∧
    Integrable (fun X => huangPrimitiveOrbital H X
      (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length)) (wpProbability G g n) ∧
    (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
      ((Q : ℝ) * d.length)| ∂wpProbability G g n) ≤ huangPolynomialNorm b p *
      (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
        (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I + (n : ℝ) * J * (Q : ℝ) ^ 2) := by
  have hfull := (trace_expectation G H A B W b d g n Q hg hn hQ p hdeg).1
  have ht := polynomial_test_admissible b d.length d.bound (zero_le_one.trans d.length_ge_one)
    d.bound_nonneg d.convolution_tests (Polynomial.X * p) Q hdeg
  have horb := A.orbital_integrable g n hg _ _ _ ht
  refine ⟨hfull, horb, ?_⟩
  let N := huangPolynomialNorm b p
  let C := (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I +
    (n : ℝ) * J * (Q : ℝ) ^ 2
  have hN : 0 ≤ N :=
    (huangPolynomialBound_norm b p (zero_le_one.trans d.multiplier_gt_one.le)).1
  have hnr : realPolynomialNorm p ≤ N :=
    realPolynomialNorm_le_actual b p d.multiplier_gt_one.le
  have hbd := hbounds Q p hQ hdeg
  have hi : |identityTerm b p| ≤ I * N := hbd.1.trans (mul_le_mul_of_nonneg_left hnr hI)
  have hp : |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * N :=
    hbd.2.trans (mul_le_mul_of_nonneg_left hnr (by positivity))
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q)
    (truncationHeight_ge_one d.length Q (zero_le_one.trans d.length_ge_one))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpoint (X : G.Moduli g n (fun _ => 0)) :
      |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length)| ≤
        N * actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length + N * C := by
    have he := trace_identity G H A B W b d g n Q hg hn hQ p hdeg X
    have htrace := (trace_domination G H A B W b d g n Q hg hn hQ p hdeg X).2
    have hsi : |(surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p| ≤
        (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * (I * N) := by
      rw [abs_mul, abs_of_nonneg harea.1]
      exact mul_le_mul harea.2 hi (abs_nonneg _) (by positivity)
    have hsp : |(n : ℝ) * parabolicTerm b p d.length Q| ≤ (n : ℝ) * (J * (Q : ℝ) ^ 2 * N) := by
      rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul_of_nonneg_left hp hn0
    have he' : huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
          ((Q : ℝ) * d.length) =
        actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length -
          (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p -
          (n : ℝ) * parabolicTerm b p d.length Q := by linarith
    rw [he']
    calc
      _ ≤ |actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length| +
          |(surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p| +
          |(n : ℝ) * parabolicTerm b p d.length Q| := (abs_sub _ _).trans (by
            gcongr
            exact abs_sub _ _)
      _ ≤ N * actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length +
          (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * (I * N) +
          (n : ℝ) * (J * (Q : ℝ) ^ 2 * N) := by linarith
      _ = _ := by dsimp only [C]; ring
  have hcmp := integral_mono horb.abs ((hfirst.1.const_mul N).add (integrable_const (N * C))) hpoint
  calc
    _ ≤ ∫ X, (N * actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length + N * C)
        ∂wpProbability G g n := hcmp
    _ = N * ((∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length
        ∂wpProbability G g n) + C) := by
      rw [integral_add (hfirst.1.const_mul N) (integrable_const (N * C)), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hfirst.2 C) hN
      dsimp only [N, C] at h ⊢
      simpa only [add_assoc, add_comm, add_left_comm] using h

end

/-- All admissible choices of the common cutoff have the full finite-parameter bounds. -/
theorem uniform_first_moment (b : HuangBump) (d : TestFacts b) :
    ∃ I J bf : ℝ, ∀ {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
      (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H),
      PaperFirstMoment G H A b d.length I J bf := by
  obtain ⟨I, J, _M, hI, hJ, _hM, hb⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  obtain ⟨bf, hbf, hp⟩ := base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  have hbounds : ∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
      |identityTerm b p| ≤ I * realPolynomialNorm p ∧
      |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p := by
    intro Q p hQ hdeg
    exact ⟨(hb Q p hQ hdeg).1, (hb Q p hQ hdeg).2.1⟩
  refine ⟨I, J, bf, ?_⟩
  intro P G H A
  refine ⟨hI, hJ, hbf, hbounds, hp, ?_⟩
  intro B W g n Q hg hn hng hQ hbase
  let := positive_cusps_probability G g n (by unfold WP.Stable; omega) hn
  have hdeg1 : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using (hbounds Q 1 hQ hdeg1).1
  have hfirst := trace_base_bound G H A B W b d I bf hI hbf hid hp g n Q hg hn hng hQ hbase
  exact ⟨hfirst, absolute_bound G H A B W b d I J bf hI hJ hbounds g n Q hg hn hQ hfirst⟩

/-- J.9 with the cutoff and all scalar constants chosen before the geometry. -/
theorem paper_first_moment (b : HuangBump) :
    ∃ L Z I J bf : ℝ, 1 ≤ L ∧ 0 ≤ Z ∧ 1 < huangMultiplierA b ∧
      (∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z) ∧
      ∀ {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
        (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H),
        PaperFirstMoment G H A b L I J bf := by
  obtain ⟨L, Z, hL, hZ, ha, ht⟩ := actual_bump_tests b
  obtain ⟨I, J, bf, hm⟩ :=
    uniform_first_moment.{u, v, w} b ⟨L, Z, hL, hZ, ha, ht⟩
  exact ⟨L, Z, I, J, bf, hL, hZ, ha, ht, hm⟩

end WP.V5.Spectral.SharpFirstMoment.Paper
