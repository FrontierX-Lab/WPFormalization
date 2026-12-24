import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Density
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The literal half-open period rectangle in PHYSICAL height, not logheight. -/
def physicalPeriodBand (a b : ℝ) : Set ℍ :=
  {z | z.re∈Ico 0 1 ∧ z.im∈Icc a b}

theorem measurableSet_physicalPeriodBand (a b : ℝ) : MeasurableSet (physicalPeriodBand a b) :=
  (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_Icc.preimage UpperHalfPlane.continuous_im.measurable)

theorem complex_image_physicalPeriodBand_inter (a b : ℝ) (ha : 0<a)
    (T : Set (ℝ × ℝ)) :
    UpperHalfPlane.coe '' ((fun z : ℍ => (z.re,z.im)) ⁻¹' T ∩ physicalPeriodBand a b)=
      Complex.measurableEquivRealProd.symm '' (T ∩ ((Ico (0:ℝ) 1) ×ˢ Icc a b)) := by
  ext z
  constructor
  · rintro ⟨w,⟨hw,hwS⟩,rfl⟩
    exact ⟨(w.re,w.im),⟨hw,hwS⟩,rfl⟩
  · rintro ⟨p,⟨hT,hR⟩,rfl⟩
    exact ⟨⟨⟨p.1,p.2⟩,ha.trans_le hR.2.1⟩,⟨hT,hR⟩,rfl⟩

/-- Exact coordinate pushforward of the EXISTING actual Poincare area.
The half-open seam is retained and the density is literally1/y². -/
theorem physical_period_area_map (a b : ℝ) (ha : 0<a) :
    Measure.map (fun z : ℍ => (z.re,z.im)) ((volume : Measure ℍ).restrict (physicalPeriodBand a b))=
      ((volume.prod volume).restrict ((Ico (0:ℝ) 1) ×ˢ Icc a b)).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2)) := by
  have hxy : Measurable (fun z : ℍ => (z.re,z.im)) := by fun_prop
  ext T hT
  rw [Measure.map_apply hxy hT,Measure.restrict_apply (hxy hT),
    UpperHalfPlane.volume_eq_lintegral,complex_image_physicalPeriodBand_inter a b ha T,
    ←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    withDensity_apply _ hT,Measure.restrict_restrict hT]
  simp only [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  rfl

end WP.V5.Stage1.CuspFourier
