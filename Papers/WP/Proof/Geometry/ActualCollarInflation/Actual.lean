import Papers.WP.Proof.Geometry.ActualCollarInflation.Area
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.SimpleCollarEnergy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CollarInflation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry
open Axial Axial.Classification
open scoped _root_.Topology UpperHalfPlane MatrixGroups ENNReal

/-- Literal period-one radial density of the ADDED conformal collar area.
This is constructed from the proved smooth profile, not an area field. -/
def addedCoordinateMeasure (b ell R:ℝ):Measure (ℝ×ℝ):=
  ((volume.withDensity (fun r:ℝ=>ENNReal.ofReal (addedFermiArea b ell r))).restrict (Ioo (-R) R)).prod
    (volume.restrict (Ico (0:ℝ) 1))

/-- The SAME actual quotient projection in the SAME physical axis frame. -/
def actualFermiMap (Γ:Subgroup SL(2,ℝ)) (A:SL(2,ℝ)) (ell:ℝ) (p:ℝ×ℝ):OrbitSurface Γ:=
  OrbitSurface.projection Γ (A • fermiPoint p.1 (ell*p.2))

lemma actual_fermi_map_continuous (Γ:Subgroup SL(2,ℝ)) (A:SL(2,ℝ)) (ell:ℝ):
    Continuous (actualFermiMap Γ A ell) := by
  exact (OrbitSurface.continuous_projection Γ).comp (continuous_const_smul A |>.comp
    (fermiChart.symm.continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))))

/-- The constructed positive ADDED area measure on the original actual
surface. Only local collar inflation is asserted, not global cusp filling. -/
def actualAddedMeasure (Γ:Subgroup SL(2,ℝ)) (A:SL(2,ℝ)) (b ell R:ℝ):Measure (OrbitSurface Γ):=
  (addedCoordinateMeasure b ell R).map (actualFermiMap Γ A ell)

lemma actual_added_mass_eq_radial (Γ:Subgroup SL(2,ℝ)) (A:SL(2,ℝ)) (b ell R:ℝ):
    actualAddedMeasure Γ A b ell R univ=
      ∫⁻r in Ioo (-R) R,ENNReal.ofReal (addedFermiArea b ell r) := by
  rw [actualAddedMeasure,Measure.map_apply (actual_fermi_map_continuous Γ A ell).measurable MeasurableSet.univ,
    Set.preimage_univ]
  change ((volume.withDensity (fun r:ℝ=>ENNReal.ofReal (addedFermiArea b ell r))).restrict (Ioo (-R) R)).prod
    (volume.restrict (Ico (0:ℝ) 1)) univ=_
  rw [←Set.univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ,Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one]
  rw [withDensity_apply _ measurableSet_Ioo]

/-- Actual SAME-surface added collar area, uniformly in ALL widths and
axis frames. The physical length ell occurs exactly once in the denominator.
No expected area, count or spectral comparison is assumed. -/
theorem actual_added_collar_area (Γ:Subgroup SL(2,ℝ)) (A:SL(2,ℝ))
    (b ell R:ℝ) (hb:0<b) (hell:0<ell):
    actualAddedMeasure Γ A b ell R univ ≤ ENNReal.ofReal (100*b^2/ell) := by
  obtain ⟨hi,hbound⟩:=actual_radial_added_area b ell hb hell
  rw [actual_added_mass_eq_radial]
  calc
    _ ≤ ∫⁻r:ℝ,ENNReal.ofReal (addedFermiArea b ell r):=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (∫r:ℝ,addedFermiArea b ell r):=
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
        (fun r=>added_fermi_area_nonneg b ell r hb hell))).symm
    _ ≤ _:=ENNReal.ofReal_le_ofReal hbound

/-- For an ORIGINAL simple loop, genuine geometric injectivity is supplied
internally by its true simple-collar producer. It is not a new field in the
regularization or an assumed coordinate law. -/
lemma actual_simple_collar_map_injective (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f:ClosedLoop (OrbitSurface Γ)) (hf:f.Simple)
    (F:C(unitInterval,ℍ)) (hF:∀t,OrbitSurface.projection Γ (F t)=f.map t)
    (gamma:Γ) (hend:F 1=(gamma:SL(2,ℝ)) • F 0)
    (hgamma:2< |Matrix.trace (gamma:SL(2,ℝ)).val|)
    (R:ℝ) (hwidth:R ≤ Real.arsinh (1/Real.sinh (translationLength (gamma:SL(2,ℝ))/2))) :
    InjOn (actualFermiMap Γ (conjugator gamma hgamma) (translationLength (gamma:SL(2,ℝ))))
      (Ioo (-R) R ×ˢ Ico (0:ℝ) 1) := by
  have hinj:=actual_simple_collar_period_strip_injective Γ f hf F hF gamma hend hgamma R hwidth
  intro p hp q hq he
  have hp':(conjugator gamma hgamma) • fermiPoint p.1 (translationLength (gamma:SL(2,ℝ))*p.2)∈
      conjugatedFermiPeriodStrip (conjugator gamma hgamma) (translationLength (gamma:SL(2,ℝ))) R:=
    ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hq':(conjugator gamma hgamma) • fermiPoint q.1 (translationLength (gamma:SL(2,ℝ))*q.2)∈
      conjugatedFermiPeriodStrip (conjugator gamma hgamma) (translationLength (gamma:SL(2,ℝ))) R:=
    ⟨_,⟨q,hq,rfl⟩,rfl⟩
  have hz:=hinj hp' hq' he
  apply (physicalFermiHomeomorph (translationLength (gamma:SL(2,ℝ)))
    (translationLength_pos gamma hgamma).ne').injective
  exact (isometry_smul ℍ (conjugator gamma hgamma)).injective hz

end WP.V5.Spectral.CollarInflation
