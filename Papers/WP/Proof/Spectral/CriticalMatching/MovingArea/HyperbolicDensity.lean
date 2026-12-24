import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory
open scoped UpperHalfPlane NNReal

/-- The actual Poincare density in the existing complex coordinates. Values
outside H² are irrelevant to all image integrals below. -/
def euclideanDensity (z : ℂ) : ℝ := 1/z.im^2

/-- Bochner integration against the EXISTING actual H² area equals the
weighted complex Lebesgue integral. This derives the density rather than
introducing a new measure or an area-compatibility field. -/
theorem integral_hyperbolic_eq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℍ) (hs : MeasurableSet s) (g : ℍ → E) :
    (∫ z in s, g z ∂(volume : Measure ℍ)) =
      ∫ w in ((↑) : ℍ → ℂ) '' s, euclideanDensity w • g (UpperHalfPlane.ofComplex w)
        ∂(volume : Measure ℂ) := by
  let d : ℍ → NNReal := fun z => (1/NNReal.mk z.im z.im_pos.le)^2
  have hd : Continuous d := by
    dsimp only [d]
    refine .pow (.div₀ continuous_const ?_ ?_) 2
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun z => NNReal.ne_iff.mp z.im_ne_zero
  rw [UpperHalfPlane.volume_def]
  rw [setIntegral_withDensity_eq_setIntegral_smul hd.measurable g hs]
  have hp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have he := hp.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe
    (fun w : ℂ => euclideanDensity w • g (UpperHalfPlane.ofComplex w)) s
  rw [Measure.restrict_restrict_of_subset (image_subset_range UpperHalfPlane.coe s)] at he
  rw [he]
  apply setIntegral_congr_fun hs
  intro z _
  simp only [d,NNReal.smul_def,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_mk,
    div_pow,one_pow,euclideanDensity,UpperHalfPlane.ofComplex_apply]
  rfl

end WP.V5.Stage1.MovingArea
