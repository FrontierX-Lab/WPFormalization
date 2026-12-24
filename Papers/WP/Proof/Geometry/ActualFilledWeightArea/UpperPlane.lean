import Papers.WP.Proof.Geometry.CayleyAreaChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

lemma original_ofComplex_measurable : Measurable UpperHalfPlane.ofComplex := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  have he : (fun z : ℂ => (UpperHalfPlane.ofComplex z : ℂ)) =
      (fun z : ℂ => if 0 < z.im then z else ((Classical.choice (inferInstance : Nonempty ℍ) : ℍ) : ℂ)) := by
    funext z
    simp only [UpperHalfPlane.ofComplex_apply_eq_ite]
    split_ifs <;> rfl
  change Measurable (fun z : ℂ => (UpperHalfPlane.ofComplex z : ℂ))
  rw [he]
  exact Measurable.ite (isOpen_lt continuous_const Complex.continuous_im).measurableSet measurable_id measurable_const

/-- Actual invariant H2 area in the ORIGINAL complex coordinate, with its
literal coefficient dxdy/y^2 and actual upper-half-plane support. -/
lemma original_upperplane_area_map :
    Measure.map UpperHalfPlane.coe (volume : Measure ℍ) =
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict
        {z : ℂ | 0 < z.im} := by
  ext t ht
  rw [Measure.map_apply UpperHalfPlane.measurable_coe ht,UpperHalfPlane.volume_eq_lintegral,
    Measure.restrict_apply ht,withDensity_apply _ (ht.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet)]
  rw [Set.image_preimage_eq_inter_range,UpperHalfPlane.range_coe]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]

/-- Change of variables for a measurable actual density under a genuine
measurable map. This small measure identity is used by both original
old and center chart realizations below. -/
lemma map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (hf : Measurable f) (w : Y → ℝ≥0∞) (hw : Measurable w) :
    Measure.map f (μ.withDensity (w ∘ f)) = (Measure.map f μ).withDensity w := by
  ext t ht
  rw [Measure.map_apply hf ht,withDensity_apply _ (hf ht),withDensity_apply _ ht,setLIntegral_map ht hw hf]
  rfl

/-- Exact old H2 area integral on every Borel piece in its original
coordinate; this is not an independent area law for the new metric. -/
lemma original_upperplane_set_lintegral (s : Set ℍ) (hs : MeasurableSet s)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in s,f (z:ℂ) ∂(volume : Measure ℍ)) =
      ∫⁻ w in UpperHalfPlane.coe '' s, ENNReal.ofReal (1/w.im^2)*f w := by
  have hMP : MeasurePreserving UpperHalfPlane.coe (volume : Measure ℍ)
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict
        {z : ℂ | 0 < z.im}) := ⟨UpperHalfPlane.measurable_coe,original_upperplane_area_map⟩
  have h := hMP.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe f s
  have him : MeasurableSet (UpperHalfPlane.coe '' s) := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs
  have hsub : UpperHalfPlane.coe '' s ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  rw [Measure.restrict_restrict him,Set.inter_eq_left.mpr hsub] at h
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) hf him] at h
  exact h
end WP.V5.Spectral.FilledWeightArea
