import Papers.WP.Proof.Geometry.ActualModifiedL2.CoordinateBound

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModifiedL2
open WP.Geometry.HyperbolicModel WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The exact SAME physical Fermi area pushes to original quotient area
on any true injective Borel piece. This is proved from the actual global
Fermi homeomorphism, SL area invariance and the real quotient area theorem. -/
theorem actual_fermi_piece_map_le (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hinj : InjOn (actualFermiMap Γ A ell) S) :
    Measure.map (actualFermiMap Γ A ell) ((physicalFermiArea ell).restrict S) ≤ OrbitSurface.area Γ := by
  let e : (ℝ × ℝ) ≃ₜ ℍ := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul A)
  have hmA : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  have hm : MeasurePreserving e (physicalFermiArea ell) volume :=
    hmA.comp (physicalFermiHomeomorph_measurePreserving ell hell)
  have hmap : Measure.map e ((physicalFermiArea ell).restrict S) = volume.restrict (e '' S) := by
    rw [← hm.map_eq, e.measurableEmbedding.restrict_map, e.injective.preimage_image]
  have himage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  have hproj : InjOn (OrbitSurface.projection Γ) (e '' S) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ heq
    exact congrArg e (hinj hp hq heq)
  have hp := OrbitSurface.measurePreserving_projection_area_restrict Γ himage hproj
  change Measure.map (OrbitSurface.projection Γ ∘ e) ((physicalFermiArea ell).restrict S) ≤ _
  rw [← Measure.map_map (OrbitSurface.measurable_projection Γ) e.continuous.measurable, hmap, hp.map_eq]
  exact Measure.restrict_le_self

/-- Genuine actual added-collar measure domination. The intermediate
geometric injection is discharged internally for each actual source class
by the subsequent original catalogue consumer. -/
theorem actual_added_measure_le_old (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2,ℝ)) (b ell R : ℝ)
    (hb : 0 < b) (hell : 0 < ell)
    (hinj : InjOn (actualFermiMap Γ A ell) (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)) :
    actualAddedMeasure Γ A b ell R ≤
      ENNReal.ofReal (collarDominationFactor b ell) • OrbitSurface.area Γ := by
  have h := Measure.map_mono (added_coordinate_measure_le_old b ell R hb hell)
    (actual_fermi_map_continuous Γ A ell).measurable
  rw [Measure.map_smul _ (actual_fermi_map_continuous Γ A ell).measurable.aemeasurable] at h
  apply h.trans
  intro s
  exact mul_le_mul le_rfl ((actual_fermi_piece_map_le Γ A ell hell _
    (measurableSet_Ioo.prod measurableSet_Ico) hinj) s) bot_le bot_le
end WP.V5.Spectral.ModifiedL2
