import Papers.WP.Proof.Spectral.Huang.SimpleIntegralCusp
import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierSplit
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.RetainedCuspPolynomial
import Papers.WP.Proof.Spectral.Huang.Nonsimple.NonsimpleOrbitalExpansion

/-! Cusp polynomiality of the finite coefficients obtained by the unit-length split. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External RetainedProof LeadingPantsVolumeProof CoefficientComposite
open Finset Polynomial MeasureTheory

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T B : ℝ}

/-- Integrate the actual pointwise polynomial at the finite interpolation
nodes on each edge domain. The fibre depends on the chosen test, not the
ambient cusp count. -/
theorem long_pattern_cusp_polynomial (hw : WeightedEdgeControl A longPart)
    (j : ℕ) (hf : HuangTest f T B) (h a k : ℕ) (hs : Stable h (a + k))
    (hk : 1 ≤ k) (p : CarrierPattern k) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) =
      actualPatternCoefficient G A h a k hs p n j j (longPart f) T := by
  have hst : 3 ≤ 2 * h + a + k := by unfold Stable at hs; omega
  apply integral_cusp_polynomial_of_node_integrability volume (j + 1)
    (fun n y => edgeFibre A h a k hs p (longPart f) T y *
      retainedKernelCoefficient G p n h a j j (p.slotLengths y))
  · apply ae_of_all
    intro y
    by_cases hy : ∀ e, 0 < y e
    · have hx := p.slotLengths_positive y hy
      obtain ⟨q, hq, he⟩ := retainedKernelCoefficient_cusp_polynomial_of_shifted G p h a j j hst
        (p.slotLengths y) (fun r _ => localShiftedCoefficient_cusp_polynomial G (r.val.shift h)
          (r.val.deficit h a) (r.val.outside a) r.val.star.val.card (j - r.val.deficit h a)
          (blockLengths r.val.star (p.slotLengths y)) (p.block_nonempty r.val.star).card_pos
          (record_shift_outside_identity r hst)
          (fun i => (hx (r.val.star.val.orderEmbOfFin rfl i)).le))
      refine ⟨C (edgeFibre A h a k hs p (longPart f) T y) * q, natDegree_mul_le.trans
        (by simpa only [natDegree_C, zero_add] using hq), ?_⟩
      intro n
      rw [eval_mul, eval_C, he]
    · refine ⟨0, by simp, ?_⟩
      intro n
      rw [eval_zero, edge_fibre_zero_nonpositive A h a k hs p (longPart f) T y hy, zero_mul]
  · intro n _
    exact actual_retained_coefficient_integrable_with_weight G H A longPart hw
      h a k hs p n j j f T B hk hf

/-- The literal normalized sum over all pairings retains its degree bound. -/
theorem long_carrier_cusp_polynomial (hw : WeightedEdgeControl A longPart)
    (j : ℕ) (hf : HuangTest f T B) (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) =
      actualCarrierCoefficient G A h a k hs n j j (longPart f) T := by
  choose q hq he using long_pattern_cusp_polynomial G H A hw j hf h a k hs hk
  refine ⟨C ((k.factorial : ℝ)⁻¹) * (∑ p, q p), ?_, ?_⟩
  · exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact natDegree_sum_le_of_forall_le _ _ (fun p _ => hq p))
  · intro n
    simp only [actualCarrierCoefficient, eval_mul, eval_C, eval_finsetSum, he]

/-- On every admissible test, including its short and long parts and all
actual carrier types, the split coefficient is polynomial in the cusp count. -/
theorem split_integral_cusp_polynomial (hw : WeightedEdgeControl A longPart)
    (j : ℕ) (hj : 1 ≤ j) (hf : HuangTest f T B) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j + 1 ∧ ∀ n : ℕ, p.eval (n : ℝ) =
      actualSimpleCoefficient G n j j f + actualNonsimpleCoefficient G A n j j (longPart f) T := by
  classical
  have hType (c : HuangCarrierTypes T) :=
    long_carrier_cusp_polynomial G H A hw j hf c.val.1 c.val.2.1 c.val.2.2
      c.property.2.1 c.property.1
  choose q hq he using hType
  obtain ⟨U, hU, hUneval⟩ := simple_integral_cusp_polynomial G j hj hf
  refine ⟨U + ∑ c, q c, natDegree_add_le_of_degree_le hU
    (natDegree_sum_le_of_forall_le _ _ (fun c _ => hq c)), ?_⟩
  intro n
  rw [eval_add, eval_finsetSum, hUneval]
  simp only [actualNonsimpleCoefficient, he]

end WP.V5.Spectral.RecordsProof
