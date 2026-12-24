import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.CuspPolynomialIntegration
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.RetainedCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.SourceCuspPolynomiality
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.RetainedCoefficientIntegrability
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.Identification

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External RetainedProof CriticalCountProof CoefficientComposite ZeroCuspTransfer
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Finset Polynomial MeasureTheory Set Filter

private lemma repetitionSeries_mul_kernel (f W : ℝ → ℝ) (x : ℝ) :
    repetitionSeries f W x = repetitionSeries f (fun _ => 1) x * W x := by
  simp only [repetitionSeries, repetitionTerm, mul_one, tsum_mul_right]

/-- The assembly of Huang Theorem 3.11 on the actual source. Its local inputs
are precisely cusp polynomiality for the combined simple kernel and for each
shifted WP ratio coefficient. The same weighted integrands and fixed type
exhaustion reconstruct every actual coefficient, including n = 0. -/
theorem sourceCuspPolynomiality_of_kernel_coefficients {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (Bsrc : SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (hSimple : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, 0 < x → ∃ q : Polynomial ℝ,
      q.natDegree ≤ j + 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) = simpleVolumeCoefficient G n j j x)
    (hShifted : ∀ (H₀ δ a k j : ℕ) (x : Fin k → ℝ),
      1 ≤ k → 1 ≤ δ → 2 * H₀ + a = δ + k → (∀ i, 0 ≤ x i) →
      ∃ q : Polynomial ℝ, q.natDegree ≤ j ∧ ∀ n : ℕ, a ≤ n →
        q.eval (n : ℝ) = localShiftedCoefficient G n H₀ δ (n - a) k x j) :
    SourceCuspPolynomiality G H A Bsrc Wsrc Dsrc := by
  intro j hj f
  let T := testCutoff f
  let B := testAmplitude f
  have hf : HuangTest f T B := test_valid f
  have hSimpleIntegrated : ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = actualSimpleCoefficient G n j j f := by
    apply integral_cusp_polynomial_of_node_integrability (volume.restrict (Ioi 0)) (j + 1)
      (fun n => repetitionSeries f (simpleVolumeCoefficient G n j j))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      obtain ⟨q, hq, he⟩ := hSimple j hj x hx
      refine ⟨C (repetitionSeries f (fun _ => 1) x) * q, natDegree_mul_le.trans (by simpa only
        [natDegree_C, zero_add] using hq), ?_⟩
      intro n
      rw [eval_mul, eval_C, he]
      exact (repetitionSeries_mul_kernel f (simpleVolumeCoefficient G n j j) x).symm
    · intro n _
      exact actual_simple_coefficient_integrable P G n j j hj f T B hf
  have hPattern (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k) (p : CarrierPattern k) :
      ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = actualPatternCoefficient G A h a k hs p n j j f T := by
    have hst : 3 ≤ 2 * h + a + k := by unfold Stable at hs; omega
    apply integral_cusp_polynomial_of_node_integrability volume (j + 1)
      (fun n y => edgeFibre A h a k hs p f T y * retainedKernelCoefficient G p n h a j j (p.slotLengths y))
    · apply ae_of_all
      intro y
      by_cases hy : ∀ e, 0 < y e
      · have hx := p.slotLengths_positive y hy
        obtain ⟨q, hq, he⟩ := retainedKernelCoefficient_cusp_polynomial_of_shifted G p h a j j hst
          (p.slotLengths y) (fun r _ => hShifted (r.val.shift h) (r.val.deficit h a) (r.val.outside a)
            r.val.star.val.card (j - r.val.deficit h a) (blockLengths r.val.star (p.slotLengths y))
            (p.block_nonempty r.val.star).card_pos (record_deficit_pos r hst)
            (record_shift_outside_identity r hst) (fun i => (hx (r.val.star.val.orderEmbOfFin rfl i)).le))
        refine ⟨C (edgeFibre A h a k hs p f T y) * q, natDegree_mul_le.trans (by simpa only
          [natDegree_C, zero_add] using hq), ?_⟩
        intro n
        rw [eval_mul, eval_C, he]
      · refine ⟨0, by simp, ?_⟩
        intro n
        rw [eval_zero, edge_fibre_zero_nonpositive A h a k hs p f T y hy, zero_mul]
    · intro n _
      exact actual_retained_coefficient_integrable G H A Bsrc Wsrc Dsrc h a k hs p n j j f T B hk hf
  have hCarrier (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k) :
      ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
        ∀ n : ℕ, q.eval (n : ℝ) = actualCarrierCoefficient G A h a k hs n j j f T := by
    choose q hq he using hPattern h a k hs hk
    refine ⟨C ((k.factorial : ℝ)⁻¹) * (∑ p, q p), ?_, ?_⟩
    · exact natDegree_mul_le.trans (by
        rw [natDegree_C, zero_add]
        exact natDegree_sum_le_of_forall_le _ _ (fun p _ => hq p))
    · intro n
      simp only [actualCarrierCoefficient, eval_mul, eval_C, eval_finsetSum, he]
  classical
  have hType (c : HuangCarrierTypes T) : ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = actualCarrierCoefficient G A c.val.1 c.val.2.1 c.val.2.2
        c.property.2.1 n j j f T := hCarrier _ _ _ c.property.2.1 c.property.1
  choose q hq he using hType
  obtain ⟨U, hU, hUneval⟩ := hSimpleIntegrated
  refine ⟨U + ∑ c, q c, natDegree_add_le_of_degree_le hU (natDegree_sum_le_of_forall_le _ _
    (fun c _ => hq c)), ?_⟩
  intro n
  rw [eval_add, eval_finsetSum, hUneval]
  simp only [he]
  exact actual_finite_coefficient_eq_canonical G H A Bsrc Wsrc Dsrc n j j f T B hj le_rfl hf

end WP.V5.Spectral.NormalBorderedRetained
