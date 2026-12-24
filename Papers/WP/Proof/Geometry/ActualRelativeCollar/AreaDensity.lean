import Papers.WP.Proof.Geometry.ActualRelativeCollar.UpstairsSmooth
import Papers.WP.Proof.Geometry.ActualModifiedL2.PieceMP

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RelativeCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

/-- Exact original area on a true physical Fermi piece. This strengthens
the already proved domination by retaining its literal restricted target. -/
lemma actual_fermi_piece_map_eq (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hinj : InjOn (actualFermiMap Γ A ell) S) :
    Measure.map (actualFermiMap Γ A ell) ((physicalFermiArea ell).restrict S) =
      (OrbitSurface.area Γ).restrict (actualFermiMap Γ A ell '' S) := by
  let e : (ℝ × ℝ) ≃ₜ ℍ := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul A)
  have hmA : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  have hm : MeasurePreserving e (physicalFermiArea ell) volume :=
    hmA.comp (physicalFermiHomeomorph_measurePreserving ell hell)
  have hmap : Measure.map e ((physicalFermiArea ell).restrict S) = volume.restrict (e '' S) := by
    rw [←hm.map_eq,e.measurableEmbedding.restrict_map,e.injective.preimage_image]
  have himage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  have hproj : InjOn (OrbitSurface.projection Γ) (e '' S) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ heq
    exact congrArg e (hinj hp hq heq)
  have hp := OrbitSurface.measurePreserving_projection_area_restrict Γ himage hproj
  change Measure.map (OrbitSurface.projection Γ ∘ e) ((physicalFermiArea ell).restrict S) = _
  rw [←Measure.map_map (OrbitSurface.measurable_projection Γ) e.continuous.measurable,hmap,hp.map_eq]
  congr 1
  rw [Set.image_image]
  rfl

private lemma actual_weighted_pushforward (Γ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ))
    (ell : ℝ) (μ : Measure (ℝ × ℝ)) (w : OrbitSurface Γ → ℝ≥0∞) (hw : Measurable w) :
    Measure.map (actualFermiMap Γ A ell) (μ.withDensity (w ∘ actualFermiMap Γ A ell)) =
      (Measure.map (actualFermiMap Γ A ell) μ).withDensity w := by
  ext s hs
  have hm := (actual_fermi_map_continuous Γ A ell).measurable
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    setLIntegral_map hs hw hm]
  rfl

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private lemma added_coordinate_density_eq (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    addedCoordinateMeasure collarB (translationLength (classDeck C.lift.group c)) (standardWidth C c) =
      ((physicalFermiArea (translationLength (classDeck C.lift.group c))).restrict
        (Ioo (-standardWidth C c) (standardWidth C c) ×ˢ Ico (0:ℝ) 1)).withDensity
        (fun p => ENNReal.ofReal (relativeFactor C c (actualFermiMap C.lift.group
          (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
          (translationLength (classDeck C.lift.group c)) p) - 1)) := by
  let ell := translationLength (classDeck C.lift.group c)
  have hell : 0 < ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  let S := Ioo (-standardWidth C c) (standardWidth C c) ×ˢ Ico (0:ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  let w : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal
    ((inflatedDensity collarB (oldFermiDensity ell p.1)/oldFermiDensity ell p.1)^2-1)
  have hw : Measurable w := by
    exact (((inflated_fermi_smooth collarB ell).continuous.comp continuous_fst).div
      ((continuous_const.mul Real.continuous_cosh).comp continuous_fst)
      (fun p => (old_fermi_density_pos ell p.1 hell).ne') |>.pow 2 |>.sub continuous_const).measurable.ennreal_ofReal
  have hdensity : (physicalFermiArea ell).withDensity w =
      volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (addedFermiArea collarB ell p.1)) := by
    rw [physicalFermiArea,←withDensity_mul _ (by fun_prop) hw]
    apply withDensity_congr_ae
    filter_upwards with p
    change ENNReal.ofReal (oldFermiDensity ell p.1) * w p = _
    rw [←ENNReal.ofReal_mul (old_fermi_density_pos ell p.1 hell).le]
    apply congrArg ENNReal.ofReal
    dsimp only [w,addedFermiArea,inflatedFermiDensity]
    field_simp [(old_fermi_density_pos ell p.1 hell).ne']
  have hA : Measurable (fun r : ℝ => ENNReal.ofReal (addedFermiArea collarB ell r)) :=
    (added_fermi_area_continuous collarB ell hell).measurable.ennreal_ofReal
  rw [addedCoordinateMeasure,Measure.prod_restrict,prod_withDensity_left hA]
  change (volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (addedFermiArea collarB ell p.1))).restrict S = _
  rw [←hdensity,restrict_withDensity hS]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [relativeFactor_standard_point C c hc p.1 p.2 hp.1]

/-- The previously constructed physical ADDED collar measure is exactly
the original quotient area times its proved smooth relative density minus
one. No measure, Jacobian, finiteness or smoothness field is supplied. -/
theorem original_class_added_measure_eq_density (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c ≤ collarDelta) :
    actualHyperbolicAddedMeasure C.lift.group collarB (classDeck C.lift.group c)
        (classDeck_hyperbolic C.lift.group c) (standardWidth C c) =
      (OrbitSurface.area C.lift.group).withDensity (fun q => ENNReal.ofReal (relativeFactor C c q - 1)) := by
  let ell := translationLength (classDeck C.lift.group c)
  let A := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let S := Ioo (-standardWidth C c) (standardWidth C c) ×ˢ Ico (0:ℝ) 1
  let w : OrbitSurface C.lift.group → ℝ≥0∞ := fun q => ENNReal.ofReal (relativeFactor C c q-1)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have hm := actual_fermi_map_continuous C.lift.group A ell
  have hinj := standard_coordinates_injective C c hc
  have himage : MeasurableSet (actualFermiMap C.lift.group A ell '' S) :=
    hS.image_of_continuousOn_injOn hm.continuousOn hinj
  have hw : Measurable w := ((relativeFactor_continuous C c hc).sub continuous_const).measurable.ennreal_ofReal
  change Measure.map (actualFermiMap C.lift.group A ell) (addedCoordinateMeasure collarB ell (standardWidth C c)) = _
  rw [added_coordinate_density_eq C c hc]
  change Measure.map (actualFermiMap C.lift.group A ell)
    (((physicalFermiArea ell).restrict S).withDensity (w ∘ actualFermiMap C.lift.group A ell)) = _
  rw [actual_weighted_pushforward _ _ _ _ w hw,
    actual_fermi_piece_map_eq C.lift.group A ell
      (translationLength_pos _ (classDeck_hyperbolic C.lift.group c)) S hS hinj,
    ←restrict_withDensity himage]
  apply Measure.restrict_eq_self_of_ae_mem
  have hwzero : ∀q, q ∉ actualFermiMap C.lift.group A ell '' S → w q = 0 := by
    intro q hq
    have hnot : q ∉ innerRegion C c := by
      intro hinner
      have hbuf := inner_subset_buffer C c hinner
      have hp := periodCoordinate_spec C c q hbuf
      have hrad := buffer_inside_standard_width ell (periodCoordinate C c q hbuf).1
        (translationLength_pos _ (classDeck_hyperbolic C.lift.group c))
        (by dsimp only [ell];rw [classDeck_length];exact hc.trans collarDelta_lt_half.le) hp.1.1
      exact hq ⟨periodCoordinate C c q hbuf,⟨hrad,hp.1.2⟩,hp.2⟩
    simp only [w,relativeFactor_eq_one_off_inner C c q hnot,sub_self,ENNReal.ofReal_zero]
  rw [ae_iff]
  rw [withDensity_apply w (show MeasurableSet {q | q ∉ actualFermiMap C.lift.group A ell '' S} from himage.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem himage.compl] with q hq
  exact hwzero q hq
end WP.V5.Spectral.RelativeCollar
