import Papers.WP.Proof.Local.FullWindowSupport.Coherence
import Papers.WP.Proof.Local.FullWindowLaws.GroupLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace WP.V5.Local.WindowSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw

/-- Restrict an EXISTING product-window law to its actual measurable coherent
locus. The AE support condition is a theorem hypothesis, not a result field. -/
def coherentWindowMeasure (μ : Measure WindowSequence) : Measure ValidWindows := μ.comap Subtype.val

theorem coherentWindowMeasure_map (μ : Measure WindowSequence) :
    (coherentWindowMeasure μ).map Subtype.val = μ.restrict {W | FiniteWindowRelations W} := by
  apply Measure.ext
  intro s hs
  calc
    _=μ ((Subtype.val : ValidWindows → WindowSequence) ''
        ((Subtype.val : ValidWindows → WindowSequence) ⁻¹' s)) :=
      (Measure.map_apply measurable_subtype_coe hs).trans
        (Measure.comap_apply (Subtype.val : ValidWindows → WindowSequence) Subtype.val_injective
          (MeasurableEmbedding.subtype_coe measurableSet_finiteWindowRelations).measurableSet_image' μ
          (hs.preimage measurable_subtype_coe))
    _=μ (s ∩ {W | FiniteWindowRelations W}) := by
      congr 1
      ext W
      simp
    _=μ.restrict {W | FiniteWindowRelations W} s := (Measure.restrict_apply hs).symm

theorem coherentWindowMeasure_isProbability (μ : Measure WindowSequence) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ W ∂μ, FiniteWindowRelations W) : IsProbabilityMeasure (coherentWindowMeasure μ) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_finiteWindowRelations).isProbabilityMeasure_comap
  simpa using hμ

/-- Genuine actual group law decoded from an existing product-window law.
No existence, statistical/Cauchy estimate or desired invariant law is input data. -/
def decodedGroupMeasure (μ : Measure WindowSequence) : Measure SurfaceGroup :=
  reconstructedGroupLaw (coherentWindowMeasure μ)

theorem decodedGroupMeasure_isProbability (μ : Measure WindowSequence) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ W ∂μ, FiniteWindowRelations W) : IsProbabilityMeasure (decodedGroupMeasure μ) := by
  let := coherentWindowMeasure_isProbability μ hμ
  exact reconstructedGroupLaw_isProbability _

theorem decoded_full_sequence_law (μ : Measure WindowSequence)
    (hμ : ∀ᵐ W ∂μ, FiniteWindowRelations W) :
    (decodedGroupMeasure μ).map (fun Γ => (actualWindows Γ).val) = μ := by
  rw [decodedGroupMeasure,reconstructedGroupLaw,
    Measure.map_map measurableEmbedding_actual_full_sequence.measurable measurable_reconstructed_surface]
  have he : (fun Γ : SurfaceGroup => (actualWindows Γ).val) ∘ surfaceMap = Subtype.val := by
    funext W
    exact congrArg Subtype.val (actual_windows_of_reconstructed W)
  rw [he,coherentWindowMeasure_map]
  exact Measure.restrict_eq_self_of_ae_mem hμ

theorem decoded_full_window_law (μ : Measure WindowSequence)
    (hμ : ∀ᵐ W ∂μ, FiniteWindowRelations W) (n : ℕ) :
    (decodedGroupMeasure μ).map (fun Γ => actualFullWindow Γ n) = μ.map (fun W => W n) := by
  calc
    _=((decodedGroupMeasure μ).map (fun Γ => (actualWindows Γ).val)).map (fun W => W n) :=
      (Measure.map_map (measurable_pi_apply n)
        measurableEmbedding_actual_full_sequence.measurable).symm
    _=μ.map (fun W => W n) := congrArg
      (fun ν : Measure WindowSequence => ν.map (fun W => W n)) (decoded_full_sequence_law μ hμ)

end WP.V5.Local.WindowSupport
