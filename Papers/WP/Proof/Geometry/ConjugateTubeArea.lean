import Papers.WP.Proof.Geometry.AxisTubeCoordinates

noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory Set Metric
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open Classification

variable (A:SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

theorem coordinates_symm_apply (p:ℝ×ℝ) :
    (coordinates A hA).symm p=conjugator A hA • planeCoordinates.symm p := by
  apply (coordinates A hA).injective
  simp [coordinates]

theorem volume_image_coordinates_symm {s:Set (ℝ×ℝ)} (hs:MeasurableSet s) :
    volume ((coordinates A hA).symm '' s)=volume s := by
  have he : (coordinates A hA).symm '' s=
      (fun z:ℍ => conjugator A hA • z) '' (planeCoordinates.symm '' s) := by
    rw [image_image]
    congr 1
    funext p
    exact coordinates_symm_apply A hA p
  rw [he]
  have hm : MeasurePreserving (fun z:ℍ => conjugator A hA • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator A hA)) volume
  have him := hm.setLIntegral_comp_emb
    (Homeomorph.smul (conjugator A hA)).measurableEmbedding (fun _ => (1:ℝ≥0∞))
    (planeCoordinates.symm '' s)
  simpa only [lintegral_one,Measure.restrict_apply_univ,volume_image_planeCoordinates_symm hs] using him.symm

theorem infDist_hyperbolicAxis (z:ℍ) :
    Metric.infDist z (range (hyperbolicAxis A hA))=
      Real.arsinh |(coordinates A hA z).1| := by
  have hset : range (hyperbolicAxis A hA)=
      (fun w:ℍ => conjugator A hA • w) '' range axis := by
    rw [←range_comp]
    rfl
  rw [hset]
  have h := Metric.infDist_image (isometry_smul ℍ (conjugator A hA))
    (x:=(conjugator A hA)⁻¹ • z) (t:=range axis)
  rw [smul_inv_smul] at h
  rw [h,infDist_axis]
  rfl

/-- A genuine period strip in the actual metric tube, expressed using the
already constructed hyperbolic element and its actual translation length. -/
def tubePeriodStrip (w:ℝ) : Set ℍ :=
  (coordinates A hA).symm ''
    (Ioo (-Real.sinh w) (Real.sinh w) ×ˢ Ico 0 (translationLength A))

theorem measurableSet_tubePeriodStrip (w:ℝ) : MeasurableSet (tubePeriodStrip A hA w) :=
  ((coordinates A hA).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico))

theorem mem_tubePeriodStrip (z:ℍ) (w:ℝ) :
    z∈tubePeriodStrip A hA w ↔
      Metric.infDist z (range (hyperbolicAxis A hA))<w ∧
      (coordinates A hA z).2∈Ico 0 (translationLength A) := by
  rw [tubePeriodStrip,(coordinates A hA).symm.image_eq_preimage_symm]
  change ((coordinates A hA z).1∈Ioo (-Real.sinh w) (Real.sinh w) ∧ _) ↔ _
  rw [infDist_hyperbolicAxis,←Real.sinh_lt_sinh,Real.sinh_arsinh,abs_lt]
  rfl

theorem volume_tubePeriodStrip (w:ℝ) :
    volume (tubePeriodStrip A hA w)=
      ENNReal.ofReal (2*translationLength A*Real.sinh w) := by
  rw [tubePeriodStrip,volume_image_coordinates_symm A hA
    (measurableSet_Ioo.prod measurableSet_Ico)]
  change (volume.prod volume) (Ioo (-Real.sinh w) (Real.sinh w) ×ˢ Ico 0 (translationLength A)) = _
  rw [Measure.prod_prod,Real.volume_Ioo,Real.volume_Ico]
  simp only [sub_neg_eq_add,sub_zero]
  rw [mul_comm,←ENNReal.ofReal_mul (translationLength_pos A hA).le]
  congr 1
  ring

/-- The original collar normalization on an actual cyclic period strip. -/
theorem volume_standard_tubePeriodStrip :
    volume (tubePeriodStrip A hA (Real.arsinh (1/Real.sinh (translationLength A/2))))=
      ENNReal.ofReal (2*translationLength A/Real.sinh (translationLength A/2)) := by
  rw [volume_tubePeriodStrip,Real.sinh_arsinh]
  congr 1
  ring

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
