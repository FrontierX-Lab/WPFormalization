import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartFourierSymbol
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UnitSquareTorusReadout
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The affine physical square changes flat area by the actual dilation
factor, so a bounded chart graph readout also bounds its torus readout. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

private def affinePhysicalSquareEquiv (c : ℂ) (δ : ℝ) (hδ : 0 < δ) : (ℝ × ℝ) ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans <|
    ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hδ.ne').unit).trans
      (Homeomorph.addLeft c)).toMeasurableEquiv

private theorem affinePhysicalSquareEquiv_apply (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (x : ℝ × ℝ) :
    affinePhysicalSquareEquiv c δ hδ x = affinePhysicalSquare c δ x := by
  apply Complex.ext <;>
    simp [affinePhysicalSquareEquiv,affinePhysicalSquare,add_assoc]

theorem affinePhysicalSquare_injective (c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    Function.Injective (affinePhysicalSquare c δ) := by
  rw [← funext (affinePhysicalSquareEquiv_apply c δ hδ)]
  exact (affinePhysicalSquareEquiv c δ hδ).injective

def physicalHalfOpenSquare (c : ℂ) (δ : ℝ) : Set ℂ :=
  affinePhysicalSquare c δ '' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)

theorem measurableSet_physicalHalfOpenSquare (c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MeasurableSet (physicalHalfOpenSquare c δ) := by
  have he : affinePhysicalSquareEquiv c δ hδ = affinePhysicalSquare c δ :=
    funext (affinePhysicalSquareEquiv_apply c δ hδ)
  rw [physicalHalfOpenSquare,← he]
  exact (affinePhysicalSquareEquiv c δ hδ).measurableSet_image.mpr
    (measurableSet_Ioc.prod measurableSet_Ioc)

/-- The normalized half-open square pushes to the actual flat chart
measure multiplied by the affine area Jacobian `δ⁻²`. -/
theorem measurePreserving_affinePhysicalSquare (c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    MeasurePreserving (affinePhysicalSquare c δ) squareCellMeasure
      (ENNReal.ofReal (δ ^ 2)⁻¹ • (volume.restrict (physicalHalfOpenSquare c δ))) := by
  let p := affinePhysicalSquare c δ
  let e := affinePhysicalSquareEquiv c δ hδ
  let s : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let K := physicalHalfOpenSquare c δ
  let t : ℝ≥0∞ := ENNReal.ofReal (δ ^ 2)⁻¹
  have he : e = p := funext (affinePhysicalSquareEquiv_apply c δ hδ)
  have hp : Measurable p := he ▸ e.measurable
  have hComp : p = (c + ·) ∘ (δ • ·) ∘ Complex.measurableEquivRealProd.symm := by
    funext x
    apply Complex.ext <;> simp [p,affinePhysicalSquare,add_assoc]
  have hScale : Measure.map (δ • ·) (volume : Measure ℂ) = t • volume := by
    have hDim : Module.finrank ℝ ℂ = 2 := by
      rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
    rw [Measure.map_addHaar_smul (volume : Measure ℂ) hδ.ne',hDim,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hδ))]
  have hAdd : MeasurePreserving (c + ·) (volume : Measure ℂ) volume :=
    measurePreserving_add_left volume c
  have hComplex := Complex.volume_preserving_equiv_real_prod.symm
  have hOwn : MeasurePreserving p volume (t • volume) := by
    refine ⟨hp,?_⟩
    rw [hComp]
    change Measure.map (((c + ·) ∘ (δ • ·)) ∘ Complex.measurableEquivRealProd.symm)
      volume = t • volume
    rw [← Measure.map_map (hAdd.measurable.comp (measurable_const_smul δ)) hComplex.measurable,
      hComplex.map_eq,← Measure.map_map hAdd.measurable (measurable_const_smul δ),hScale,
      Measure.map_smul _ hAdd.measurable.aemeasurable,hAdd.map_eq]
  have hRestrict := hOwn.restrict_preimage (measurableSet_physicalHalfOpenSquare c δ hδ)
  have hPre : p ⁻¹' K = s := preimage_image_eq _ (he ▸ e.injective)
  change MeasurePreserving p (volume.restrict (p ⁻¹' K)) ((t • volume).restrict K) at hRestrict
  rw [hPre,Measure.restrict_smul] at hRestrict
  rw [squareCellMeasure,Measure.prod_restrict]
  exact hRestrict

/-- The exact norm conversion between the physical flat chart and the
unit square has one inverse power of its positive side length. -/
theorem affine_physical_square_l2_norm (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (F : ℂ → ℂ)
    (hF : MemLp F 2 (volume.restrict (physicalHalfOpenSquare c δ))) :
    ∃ h : MemLp (F ∘ affinePhysicalSquare c δ) 2 squareCellMeasure,
      ‖h.toLp (F ∘ affinePhysicalSquare c δ)‖ = δ⁻¹ * ‖hF.toLp F‖ := by
  let K := physicalHalfOpenSquare c δ
  let t : ℝ≥0∞ := ENNReal.ofReal (δ ^ 2)⁻¹
  have hP := measurePreserving_affinePhysicalSquare c δ hδ
  have hF' : MemLp F 2 (t • volume.restrict K) := hF.smul_measure ENNReal.ofReal_ne_top
  have h := hF'.comp_measurePreserving hP
  have hFactor : t ^ ((1 / 2 : ℝ≥0∞).toReal) = ENNReal.ofReal δ⁻¹ := by
    have hExp : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by rw [ENNReal.toReal_div]; norm_num
    dsimp only [t]
    rw [hExp,← inv_pow,ENNReal.ofReal_pow (inv_nonneg.mpr hδ.le),← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  refine ⟨h,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_comp_measurePreserving hF'.aestronglyMeasurable hP,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top,hFactor,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le)]

end WP.V5.Spectral.SchulzeExact
