import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCapRootFullIntensity

/-! The original ordered one-edge measure in (X.2) is the scalar
Lebesgue measure on the same physical waist window. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CutEdgeReindex

/-- The coordinate used for the physical waist is exactly the scalar
Lebesgue coordinate in (X.2). -/
theorem original_one_waist_length_measure_map (L : ℝ) :
    (orderedLengthMeasure 1 L).map (fun x : PositiveLengths 1 => x.val 0) =
      volume.restrict (Ioc 0 L) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let V : Set (Fin 1 → ℝ) := {x | ∀ i, 0 < x i}
  let B : Set (Fin 1 → ℝ) := {x | x 0 ≤ L}
  have hV : MeasurableSet V := measurableSet_positive_lengths 1
  have hB : MeasurableSet B := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hBox : (Subtype.val : PositiveLengths 1 → (Fin 1 → ℝ)) ⁻¹' B = physicalBox 1 L := by
    ext x
    change x.val 0 ≤ L ↔ ∀ i, x.val i ≤ L
    exact ⟨fun h i => Fin.eq_zero i ▸ h,fun h => h 0⟩
  have hPre : B ∩ V = e ⁻¹' Ioc 0 L := by
    ext x
    change (x 0 ≤ L ∧ ∀ i, 0 < x i) ↔ 0 < x 0 ∧ x 0 ≤ L
    exact ⟨fun h => ⟨h.2 0,h.1⟩,fun h => ⟨h.2,fun i => Fin.eq_zero i ▸ h.1⟩⟩
  have hp : MeasurePreserving e volume volume :=
    measurePreserving_piUnique (fun _ : Fin 1 => volume)
  have hMap : (positiveLengthMeasure (r := 1)).map (Subtype.val : PositiveLengths 1 → (Fin 1 → ℝ)) =
      volume.restrict V := map_comap_subtype_coe hV _
  change ((orderedLengthMeasure 1 L).map (e ∘ Subtype.val)) = _
  rw [← Measure.map_map e.measurable measurable_subtype_coe,
    orderedLengthMeasure,← hBox,← Measure.restrict_map measurable_subtype_coe hB,
    hMap,Measure.restrict_restrict hB,hPre]
  exact (hp.restrict_preimage_emb e.measurableEmbedding (Ioc 0 L)).map_eq

theorem original_one_waist_lintegral_eq_scalar (L : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : PositiveLengths 1, f (x.val 0) ∂orderedLengthMeasure 1 L) =
      ∫⁻ l in Ioc 0 L, f l := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have h := e.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths 1))
  rw [← original_one_waist_length_measure_map L]
  exact (h.lintegral_map f).symm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
