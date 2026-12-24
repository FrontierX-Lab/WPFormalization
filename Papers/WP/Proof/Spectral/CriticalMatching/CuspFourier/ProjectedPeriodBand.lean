import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.PhysicalPeriodMeasure

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

/-- The actual physical half-open strip in the SAME cusp frame. -/
def framedPhysicalBand (P : SL(2,ℝ)) (a b : ℝ) : Set ℍ :=
  (fun z : ℍ => P • z) '' physicalPeriodBand a b

/-- Its literal image in the SAME actual quotient. Equality with the existing
closed cylinder-band object is proved separately, not assumed. -/
def physicalCuspAnnulus (Γ : Subgroup SL(2,ℝ)) (P : SL(2,ℝ)) (a b : ℝ) :
    Set (ActualPDE.Surface Γ) := OrbitSurface.projection Γ '' framedPhysicalBand P a b

theorem physicalPeriodBand_subset_quarter (P : SL(2,ℝ)) (a b : ℝ)
    (ha : 1/(2*Real.sinh (1/4))<a) :
    framedPhysicalBand P a b ⊆ cuspPeriodStrip P 1 (1/4) := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  exact ⟨by simpa only [abs_one] using hz.1,by simpa only [abs_one] using ha.trans_le hz.2.1⟩

theorem physical_annulus_quarter_injOn (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2,ℝ))
    (hf : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (a b : ℝ) (ha : 1 / (2 * Real.sinh (1 / 4)) < a) :
    InjOn (OrbitSurface.projection Γ) (framedPhysicalBand P a b) :=
  (projection_injOn_cuspPeriodStrip Γ γ hγ.1 hγ.2.1 hγ.2.2 P 1 (1/4)
    (by norm_num) (by norm_num) le_rfl hf).mono (physicalPeriodBand_subset_quarter P a b ha)

/-- The actual quotient area on every embedded physical period band. -/
theorem physical_annulus_measure_dictionary_of_embedded (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2,ℝ)) (a b : ℝ) (ha0 : 0 < a)
    (hInj : InjOn (OrbitSurface.projection Γ) (framedPhysicalBand P a b)) :
    MeasurableSet (physicalCuspAnnulus Γ P a b) ∧
    ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ P a b)≠⊤ ∧
    MeasurePreserving (fun z : ℍ => OrbitSurface.projection Γ (P • z))
      ((volume : Measure ℍ).restrict (physicalPeriodBand a b))
      ((ActualPDE.surfaceArea Γ).restrict (physicalCuspAnnulus Γ P a b)) := by
  have hD := measurableSet_physicalPeriodBand a b
  have hEmb : MeasurableEmbedding (fun z : ℍ => P • z) :=
    (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding
  have hS : MeasurableSet (framedPhysicalBand P a b) := hEmb.measurableSet_image.mpr hD
  have hB : MeasurableSet (physicalCuspAnnulus Γ P a b) :=
    hS.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn hInj
  have hMP : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hPres := (OrbitSurface.measurePreserving_projection_area_restrict Γ hS hInj).comp
    (hMP.restrict_image_emb hEmb (physicalPeriodBand a b))
  refine ⟨hB,?_,hPres⟩
  change OrbitSurface.area Γ (OrbitSurface.projection Γ '' framedPhysicalBand P a b)≠⊤
  rw [OrbitSurface.area_image Γ hS hInj]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) • physicalPeriodBand a b)≠⊤
  rw [measure_smul]
  have hsub : physicalPeriodBand a b ⊆ horoballStrip 1 (a/2) := by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1]⟩
  apply ne_of_lt
  apply (measure_mono hsub).trans_lt
  rw [volume_horoballStrip 1 (a/2) (by positivity)]
  exact ENNReal.ofReal_lt_top

/-- Actual primitive-quarter geometry gives injectivity, full restricted-area
preservation, measurability and finite annular area. The genuine universal
deep-height bound is explicit; arbitrary unit strips are not declared embedded. -/
theorem physical_annulus_measure_dictionary (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ∈primitiveParabolics Γ) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (a b : ℝ) (ha : 1/(2*Real.sinh (1/4))<a) :
    MeasurableSet (physicalCuspAnnulus Γ P a b) ∧
    ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ P a b)≠⊤ ∧
    MeasurePreserving (fun z : ℍ => OrbitSurface.projection Γ (P • z))
      ((volume : Measure ℍ).restrict (physicalPeriodBand a b))
      ((ActualPDE.surfaceArea Γ).restrict (physicalCuspAnnulus Γ P a b)) := by
  exact physical_annulus_measure_dictionary_of_embedded Γ P a b
    (lt_trans (by positivity : 0 < 1/(2*Real.sinh (1/4))) ha)
    (physical_annulus_quarter_injOn Γ γ hγ P hf a b ha)

end WP.V5.Stage1.CuspFourier
