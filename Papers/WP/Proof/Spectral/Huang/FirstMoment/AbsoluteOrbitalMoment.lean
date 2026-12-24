import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpActualFirstMoment

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
  MeasureTheory Polynomial Real Set

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

lemma full_trace_identity (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length =
      (surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p d.length Q +
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length) := by
  have h := exact_removed_trace G H A B W b d g n Q hg hn hQ p hdeg X
  dsimp only [actualRemovedTrace] at h
  linarith

/-- Own absolute orbital estimate in the exact source norm and constants. -/
theorem absolute_orbital_first_moment (b : HuangBump) (d : HuangPolynomialData G H A b)
    (I J bf : ℝ) (hI : 0 ≤ I) (hJ : 0 ≤ J) (hbf : 0 ≤ bf)
    (hbounds : ∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
      |identityTerm b p| ≤ I * realPolynomialNorm p ∧
      |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p)
    (hpar : ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 d.length Q| ≤ bf * (Q : ℝ))
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hng : n ≤ g) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ))
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length)
      (wpProbability G g n) ∧
    Integrable (fun X => huangPrimitiveOrbital H X
      (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length)) (wpProbability G g n) ∧
    (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
      ((Q : ℝ) * d.length)| ∂wpProbability G g n) ≤ huangPolynomialNorm b p *
      (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
        (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I + (n : ℝ) * J * (Q : ℝ) ^ 2) := by
  have hdeg1 : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using (hbounds Q 1 hQ hdeg1).1
  have hfirst := sharp_first_moment G H A B W b d I bf hI hbf hid hpar g n Q hg hn hng hQ hbase
  have hfull := (full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ p hdeg).1
  have ht := polynomial_test_admissible b d.length d.bound (by linarith [d.length_ge_one])
    d.bound_nonneg d.convolution_tests (Polynomial.X * p) Q hdeg
  have horb := A.orbital_integrable g n hg _ _ _ ht
  refine ⟨hfull, horb, ?_⟩
  let N := huangPolynomialNorm b p
  let C := (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I +
    (n : ℝ) * J * (Q : ℝ) ^ 2
  have hN : 0 ≤ N := (huangPolynomialBound_norm b p (by linarith [d.multiplier_gt_one])).1
  have hnr : realPolynomialNorm p ≤ N := realPolynomialNorm_le_actual b p (by linarith [d.multiplier_gt_one])
  have hbd := hbounds Q p hQ hdeg
  have hi : |identityTerm b p| ≤ I * N := hbd.1.trans (mul_le_mul_of_nonneg_left hnr hI)
  have hp : |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * N :=
    hbd.2.trans (mul_le_mul_of_nonneg_left hnr (by positivity))
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q)
    (truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one]))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpoint (X : G.Moduli g n (fun _ => 0)) :
      |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length)| ≤
        N * actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length + N * C := by
    have he := full_trace_identity G H A B W b d g n Q hg hn hQ p hdeg X
    have htrace := (polynomial_trace_domination G H A B W b d g n Q hg hn hQ p hdeg X).2
    have hsi : |(surfaceArea g n - (n : ℝ) / truncationHeight d.length Q) * identityTerm b p| ≤
        (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * (I * N) := by
      rw [abs_mul, abs_of_nonneg harea.1]
      exact mul_le_mul harea.2 hi (abs_nonneg _) (by positivity)
    have hsp : |(n : ℝ) * parabolicTerm b p d.length Q| ≤ (n : ℝ) * (J * (Q : ℝ) ^ 2 * N) := by
      rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul_of_nonneg_left hp hn0
    have he' : huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * d.length) =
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

end WP.V5.Spectral.SharpFirstMoment
