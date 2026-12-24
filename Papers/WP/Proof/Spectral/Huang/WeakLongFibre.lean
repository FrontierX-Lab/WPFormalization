import Papers.WP.Proof.Spectral.Huang.WeakLongFibreBase
import Papers.WP.Proof.Spectral.Huang.WeakCarrierInterior

/-! Estimates for the long part on the original moduli family and physical edge slots. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RecordsProof

open WP.External RetainedProof MeasureTheory Real

/-- Uniform fibre bound and physical perimeter support, including empty interior. -/
theorem long_fibre_envelope {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (M : HuangBorderedModuliFamily.{u, v, w} G) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)) (x : Fin k → ℝ),
      (∀ i, 0 < x i) → ∀ (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
        |huangCarrierFibre G M h a k hs x (longPart f) T| ≤
          K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B ∧
        (2 * T < ∑ i, x i → huangCarrierFibre G M h a k hs x (longPart f) T = 0) :=
  weak_long_fibre_of_interior G M weak_interior_short_card
    weak_interior_boundary_length

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)

/-- The edge measure uses the actual lengths, even at a self-pair. -/
theorem long_edge_fibre_envelope :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k → ∀ p : CarrierPattern k,
      ∀ (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
      Measurable (edgeFibre A h a k hs p (longPart f) T) ∧
      (∀ y : p.Edge → ℝ, |edgeFibre A h a k hs p (longPart f) T y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B) ∧
      ∀ y : p.Edge → ℝ, y ∉ edgeSupport p T → edgeFibre A h a k hs p (longPart f) T y = 0 := by
  obtain ⟨K, hK, hfibre⟩ := long_fibre_envelope G A.bordered
  refine ⟨K, hK, ?_⟩
  intro h a k hs _ p f T B hf
  refine ⟨edge_fibre_measurable A h a k hs p _ _ _ (longPart_test hf), ?_, ?_⟩
  · intro y
    by_cases hy : ∀ e, 0 < y e
    · exact (hfibre h a k hs (p.slotLengths y) (p.slotLengths_positive y hy) f T B hf).1
    · rw [edge_fibre_zero_nonpositive A h a k hs p _ _ y hy, abs_zero]
      have hK0 := zero_le_one.trans hK
      have hT := hf.1
      have hB := hf.2.1
      positivity
  · intro y hy
    by_cases hp : ∀ e, 0 < y e
    · have hlen : 2 * T < ∑ i, p.slotLengths y i :=
        lt_of_not_ge (fun h => hy ⟨hp, h⟩)
      exact (hfibre h a k hs (p.slotLengths y) (p.slotLengths_positive y hp) f T B hf).2 hlen
    · exact edge_fibre_zero_nonpositive A h a k hs p _ _ y hp

/-- Only the values of the weight on the physical support enter the estimate. -/
theorem long_weighted_fibre_integrable :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)), 1 ≤ k → ∀ p : CarrierPattern k,
      ∀ (f : ℝ → ℝ) (T B M : ℝ), HuangTest f T B → 0 ≤ M →
      ∀ q : (p.Edge → ℝ) → ℝ, Measurable q → (∀ y, y ∈ edgeSupport p T → |q y| ≤ M) →
      Integrable (fun y => edgeFibre A h a k hs p (longPart f) T y * q y) volume ∧
      |∫ y, edgeFibre A h a k hs p (longPart f) T y * q y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B * M *
          (2 * T) ^ (Fintype.card p.Edge) := by
  obtain ⟨K, hK, henv⟩ := long_edge_fibre_envelope A
  refine ⟨K, hK, ?_⟩
  intro h a k hs hk p f T B M hf hM q hq hqbound
  obtain ⟨hmeas, hbound, hzero⟩ := henv h a k hs hk p f T B hf
  have hK0 := zero_le_one.trans hK
  have hT := hf.1
  have hB := hf.2.1
  apply integrable_bounded_edge_box p T _ hT _ (hmeas.mul hq).aestronglyMeasurable
  · intro y
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ edgeSupport p T
    · rw [abs_mul]
      exact mul_le_mul (hbound y) (hqbound y hy) (abs_nonneg _) (by positivity)
    · rw [hzero y hy, zero_mul, abs_zero]
      positivity
  · intro y hy
    simp only [Pi.mul_apply]
    rw [hzero y (fun hm => hy (edgeSupport_subset_box p T hm)), zero_mul]

end WP.V5.Spectral.RecordsProof
