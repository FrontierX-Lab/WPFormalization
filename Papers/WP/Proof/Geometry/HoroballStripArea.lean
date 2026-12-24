import Papers.WP.Proof.Geometry.ParabolicHoroball
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open scoped UpperHalfPlane ENNReal
open Set MeasureTheory

namespace WP.Geometry.HyperbolicCusps

/-- A true half-open fundamental-width strip inside a horoball. -/
def horoballStrip (L Y : ℝ) : Set ℍ := {z | z.re ∈ Ico 0 L ∧ Y < z.im}

theorem measurableSet_horoballStrip (L Y : ℝ) : MeasurableSet (horoballStrip L Y) :=
  (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_Ioi.preimage UpperHalfPlane.continuous_im.measurable)

theorem complex_image_horoballStrip (L Y : ℝ) (hY : 0 < Y) :
    UpperHalfPlane.coe '' horoballStrip L Y =
      Complex.measurableEquivRealProd.symm '' ((Ico 0 L) ×ˢ (Ioi Y)) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(w.re,w.im),hw,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨⟨p.1,p.2⟩,hY.trans hp.2⟩,hp,rfl⟩

theorem lintegral_inverse_square_height (Y : ℝ) (hY : 0 < Y) :
    (∫⁻ y : ℝ in Ioi Y, ENNReal.ofReal (1 / y ^ 2)) = ENNReal.ofReal (1 / Y) := by
  have heq (y : ℝ) : 1 / y ^ 2 = y ^ (-2 : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow, one_div]
  simp_rw [heq]
  rw [ ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hY)]
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hY]
    norm_num [Real.rpow_neg_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.rpow_nonneg (hY.trans hy).le _

/-- Actual Poincare area of the half-open fundamental strip. -/
theorem volume_horoballStrip (L Y : ℝ) (hY : 0 < Y) :
    volume (horoballStrip L Y) = ENNReal.ofReal (L / Y) := by
  rw [UpperHalfPlane.volume_eq_lintegral, complex_image_horoballStrip L Y hY,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  change (∫⁻ p : ℝ × ℝ in (Ico 0 L) ×ˢ (Ioi Y),
    ENNReal.ofReal (1 / p.2 ^ 2) ∂volume.prod volume) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_inverse_square_height Y hY, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Y)]
  congr 1
  ring

end WP.Geometry.HyperbolicCusps
