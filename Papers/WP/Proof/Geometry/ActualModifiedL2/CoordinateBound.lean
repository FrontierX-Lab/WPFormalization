import Papers.WP.Proof.Geometry.ActualModifiedArea.Measure

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open Set MeasureTheory
open scoped ENNReal

/-- A per-surface finite ratio for L2 membership ONLY. It is not the
uniform norm constant used in the actual low-energy comparison. -/
def collarDominationFactor (b ell : ℝ) : ℝ := 25 * b^2 / ell^2

lemma collarDominationFactor_nonneg (b ell : ℝ) : 0 ≤ collarDominationFactor b ell := by
  unfold collarDominationFactor
  positivity

lemma added_fermi_area_le_old_multiple (b ell r : ℝ) (hb : 0 < b) (hell : 0 < ell) :
    addedFermiArea b ell r ≤ collarDominationFactor b ell * oldFermiDensity ell r := by
  have hpos := old_fermi_density_pos ell r hell
  have hle : ell ≤ oldFermiDensity ell r := by
    unfold oldFermiDensity
    nlinarith [Real.one_le_cosh r]
  have hsq : ell^2 ≤ (oldFermiDensity ell r)^2 := (sq_le_sq₀ hell.le hpos.le).mpr hle
  have hmul := mul_le_mul_of_nonneg_left hsq (collarDominationFactor_nonneg b ell)
  have hcancel : collarDominationFactor b ell * ell^2 = 25*b^2 := by
    unfold collarDominationFactor
    field_simp
  rw [hcancel] at hmul
  apply (added_fermi_area_bound b ell r hb hell).trans
  exact (div_le_iff₀ hpos).mpr (by nlinarith [hmul])

/-- Exact original coordinate measure domination, including BOTH collar
sides and the original half-open period-one angular factor. -/
theorem added_coordinate_measure_le_old (b ell R : ℝ) (hb : 0 < b) (hell : 0 < ell) :
    addedCoordinateMeasure b ell R ≤ ENNReal.ofReal (collarDominationFactor b ell) •
      ((physicalFermiArea ell).restrict (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)) := by
  have hAf : Measurable (fun r : ℝ => ENNReal.ofReal (addedFermiArea b ell r)) :=
    (added_fermi_area_continuous b ell hell).measurable.ennreal_ofReal
  have hff : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ell * Real.cosh p.1)) := by fun_prop
  have hD : (volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (addedFermiArea b ell p.1))) ≤
      ENNReal.ofReal (collarDominationFactor b ell) • physicalFermiArea ell := by
    rw [physicalFermiArea, ← withDensity_smul _ hff]
    apply withDensity_mono
    filter_upwards with p
    change ENNReal.ofReal (addedFermiArea b ell p.1) ≤
      ENNReal.ofReal (collarDominationFactor b ell) * ENNReal.ofReal (ell * Real.cosh p.1)
    rw [← ENNReal.ofReal_mul (collarDominationFactor_nonneg b ell)]
    exact ENNReal.ofReal_le_ofReal (added_fermi_area_le_old_multiple b ell p.1 hb hell)
  rw [addedCoordinateMeasure, Measure.prod_restrict, prod_withDensity_left hAf]
  change ((volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (addedFermiArea b ell p.1))).restrict
    (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)) ≤ _
  simpa only [Measure.restrict_smul] using Measure.restrict_mono (s:=Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)
    Subset.rfl hD
end WP.V5.Spectral.ModifiedL2
