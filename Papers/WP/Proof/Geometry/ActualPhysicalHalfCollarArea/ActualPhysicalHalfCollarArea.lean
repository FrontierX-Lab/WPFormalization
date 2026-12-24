import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicPieceL2
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The physical closed half-collar, with the original period-one angular
cell and actual cyclic quotient area. The waist and trimming circle are
included; no extra half factor is inserted into the physical area. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

theorem physical_closed_half_cell_area (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    physicalFermiArea ell (Icc 0 R ×ˢ Ico (0 : ℝ) 1) = ENNReal.ofReal (ell * Real.sinh R) := by
  unfold physicalFermiArea
  rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Ico)]
  change (∫⁻ p in Icc (0 : ℝ) R ×ˢ Ico (0 : ℝ) 1,
    ENNReal.ofReal (ell * Real.cosh p.1) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one]
  have hint : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Icc 0 R) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun r => mul_nonneg hell.le (Real.cosh_pos r).le))]
  apply congrArg ENNReal.ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_const_mul]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := R) (fun r _ => Real.hasDerivAt_sinh r)
    (Real.continuous_cosh.intervalIntegrable 0 R)
  rw [hFTC, Real.sinh_zero, sub_zero]

def axialClosedHalfCollarCell (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (R : ℝ) : Set ℍ :=
  (axialFermiChart A hA).symm '' (Icc 0 R ×ˢ Ico (0 : ℝ) 1)

theorem actual_closed_half_collar_cell_volume (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (R : ℝ) (hR : 0 ≤ R) :
    volume (axialClosedHalfCollarCell A hA R) =
      ENNReal.ofReal (translationLength A * Real.sinh R) := by
  let e := (axialFermiChart A hA).symm
  have hm := (axialFermiChart_symm_measurePreserving A hA).measure_preimage_emb
    e.measurableEmbedding (e '' (Icc 0 R ×ˢ Ico (0 : ℝ) 1))
  rw [preimage_image_eq _ e.injective] at hm
  exact hm.symm.trans (physical_closed_half_cell_area _ R (translationLength_pos A hA) hR)

theorem actual_cyclic_closed_half_collar_area (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (R : ℝ) (hR : 0 ≤ R) :
    letI _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
    letI _cyclicFree : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
    OrbitSurface.area (Subgroup.zpowers A)
      (OrbitSurface.projection (Subgroup.zpowers A) '' axialClosedHalfCollarCell A hA R) =
        ENNReal.ofReal (translationLength A * Real.sinh R) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  have hm : MeasurableSet (axialClosedHalfCollarCell A hA R) :=
    (axialFermiChart A hA).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod measurableSet_Ico)
  have hsub : axialClosedHalfCollarCell A hA R ⊆ axialFermiPeriodCell A hA (-1) (R + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩
  rw [OrbitSurface.area_image _ hm
    ((axialFermiPeriodCell_projection_injective A hA (-1) (R + 1)).mono hsub)]
  exact actual_closed_half_collar_cell_volume A hA R hR

end WP.V5.Stage1.FermiCollar
