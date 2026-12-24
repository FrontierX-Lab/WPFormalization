import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics
import Papers.WP.Proof.Spectral.Huang.WeakRepetitionFibre

/-! Signed fibre integrability by summing the actual widths of the repetition boxes. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP.External MeasureTheory Set RecordsProof
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)

/-- Weighted edge integration for a chosen test transformation. Applying the
identity retains the original statement. The long part removes short repeats. -/
def WeightedEdgeControl (F : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)), 1 ≤ k → ∀ p : CarrierPattern k,
      ∀ (f : ℝ → ℝ) (T B M : ℝ), HuangTest f T B → 0 ≤ M →
      ∀ q : (p.Edge → ℝ) → ℝ, Measurable q → (∀ y, y ∈ edgeSupport p T → |q y| ≤ M) →
      Integrable (fun y => edgeFibre A h a k hs p (F f) T y * q y) volume ∧
      |∫ y, edgeFibre A h a k hs p (F f) T y * q y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * Real.exp T * B * M *
          (2 * T) ^ (Fintype.card p.Edge)

/-- The actual fibre times any genuinely measurable weight bounded on its
literal support is integrable. The bound is used only on the physical support. -/
theorem actual_weighted_fibre_integrable :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)), 1 ≤ k → ∀ p : CarrierPattern k,
      ∀ (f : ℝ → ℝ) (T B M : ℝ), HuangTest f T B → 0 ≤ M →
      ∀ q : (p.Edge → ℝ) → ℝ, Measurable q → (∀ y, y ∈ edgeSupport p T → |q y| ≤ M) →
      Integrable (fun y => edgeFibre A h a k hs p f T y * q y) volume ∧
      |∫ y, edgeFibre A h a k hs p f T y * q y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * Real.exp T * B * M *
          (2 * T) ^ (Fintype.card p.Edge) := by
  obtain ⟨K, hK, hRep⟩ := weak_repeated_fibre G A.bordered
  refine ⟨K * repetitionMass, one_le_mul_of_one_le_of_one_le hK one_le_repetitionMass, ?_⟩
  intro h a k hs hk p f T B M hf hM q hq hqbound
  let i : Fin k := ⟨0, hk⟩
  let e := p.edgeOfSlot i
  let F (y : p.Edge → ℝ) := edgeFibre A h a k hs p f T y * q y
  let D := K * (carrierComplexity h a k : ℝ) * (1 + T) * Real.exp T * B * M
  have hK₀ := zero_le_one.trans hK
  have hB := hf.2.1
  have hT := hf.1
  have hD : 0 ≤ D := by unfold D; positivity
  have hz (y : p.Edge → ℝ) (hy : y ∉ edgeSupport p T) : F y = 0 := by
    unfold F
    apply mul_eq_zero_of_left
    by_cases hp : ∀ j, 0 < y j
    · exact (hRep h a k hs _ (p.slotLengths_positive y hp) i f T B hf).2
        (lt_of_not_ge (fun hle => hy ⟨hp, hle⟩))
    · exact edge_fibre_zero_nonpositive A h a k hs p f T y hp
  rcases hT.eq_or_lt with hzero | hpos
  · have hF : F = fun _ => 0 := by
      funext y
      apply hz
      intro hy
      have hb := (edgeSupport_subset_box p T hy) e (mem_univ e)
      have he := hy.1 e
      linarith [hb.2]
    change Integrable F volume ∧ |∫ y, F y| ≤ _
    rw [hF, integral_zero, abs_zero]
    have hR := zero_le_one.trans one_le_repetitionMass
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hBound (y : p.Edge → ℝ) : |F y| ≤ D * repeatedEdgeCost p e T y := by
    by_cases hy : y ∈ edgeSupport p T
    · have hfb := (hRep h a k hs (p.slotLengths y) (p.slotLengths_positive y hy.1) i f T B hf).1
      rw [show F y = edgeFibre A h a k hs p f T y * q y from rfl, abs_mul,
        repeatedEdgeCost_eq p e T hy]
      refine (mul_le_mul hfb (hqbound y hy) (abs_nonneg _) ((abs_nonneg _).trans hfb)).trans_eq ?_
      unfold D
      change _ * repeatHarmonic T (y e) * M = _
      ring
    · rw [hz y hy, abs_zero]
      exact mul_nonneg hD (repeatedEdgeCost_nonneg p e T y)
  obtain ⟨hi, hEq⟩ := repeatedEdgeCost_integral p e T hpos
  have hF : Integrable F volume :=
    (hi.const_mul D).mono'
      ((edge_fibre_measurable A h a k hs p f T B hf).mul hq).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hBound y)
  refine ⟨hF, ?_⟩
  change |∫ y, F y| ≤ _
  apply (abs_integral_le_integral_abs.trans (integral_mono hF.abs (hi.const_mul D) hBound)).trans_eq
  rw [integral_const_mul, hEq]
  unfold D
  ring

/-- Genuine integrability of the actual intrinsic fibre in actual edge
coordinates, including the exact edge-box volume and signed integral bound. -/
theorem actual_edge_fibre_integrable :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)), 1 ≤ k → ∀ p : CarrierPattern k,
      ∀ (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
      Integrable (edgeFibre A h a k hs p f T) volume ∧
      |∫ y, edgeFibre A h a k hs p f T y| ≤
        K * (carrierComplexity h a k : ℝ) * (1 + T) * Real.exp T * B *
          (2 * T) ^ (Fintype.card p.Edge) := by
  obtain ⟨K, hK, h⟩ := actual_weighted_fibre_integrable A
  refine ⟨K, hK, ?_⟩
  intro g a k hs hk p f T B hf
  simpa only [mul_one] using
    h g a k hs hk p f T B 1 hf zero_le_one (fun _ => 1) measurable_const (fun _ _ => by simp)

end WP.V5.Spectral.RetainedProof
