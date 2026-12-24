import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.ActualHyperbolicWeakEnergy

/-! The positive physical area density controls ordinary cell L2. The
period cell is genuinely half-open; the extra angular endpoint is a null
line, and no boundary value is discarded in the weak function itself. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem volume_le_scaled_physicalFermiArea (ell : ℝ) (hell : 0 < ell) :
    (volume : Measure Plane) ≤ ENNReal.ofReal ell⁻¹ • physicalFermiArea ell := by
  have hd : (fun _ : Plane => (1 : ℝ≥0∞)) ≤ᵐ[volume]
      fun p => ENNReal.ofReal ell⁻¹ * ENNReal.ofReal (ell * Real.cosh p.1) := by
    filter_upwards with p
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hell.le)]
    have h : (1 : ℝ) ≤ ell⁻¹ * (ell * Real.cosh p.1) := by
      rw [← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
      exact Real.one_le_cosh _
    exact_mod_cast ENNReal.ofReal_le_ofReal h
  calc
    (volume : Measure Plane) = volume.withDensity (fun _ => (1 : ℝ≥0∞)) :=
      (withDensity_one (μ := (volume : Measure Plane))).symm
    _ ≤ volume.withDensity (fun p =>
        ENNReal.ofReal ell⁻¹ * ENNReal.ofReal (ell * Real.cosh p.1)) :=
      withDensity_mono hd
    _ = ENNReal.ofReal ell⁻¹ • physicalFermiArea ell := by
      exact withDensity_smul _ (by fun_prop)

theorem physicalFermiArea_memLp_closed_cell (ell lo hi : ℝ) (hell : 0 < ell)
    {u : Plane → ℂ}
    (hu : MemLp u 2 ((physicalFermiArea ell).restrict
      (Icc lo hi ×ˢ Ico (0 : ℝ) 1))) :
    MemLp u 2 (modeCellMeasure lo hi) := by
  have hm := Measure.restrict_mono_measure
    (s := Icc lo hi ×ˢ Ico (0 : ℝ) 1) (volume_le_scaled_physicalFermiArea ell hell)
  rw [Measure.restrict_smul] at hm
  have hlp := hu.of_measure_le_smul ENNReal.ofReal_ne_top hm
  have hcell : (volume : Measure Plane).restrict (Icc lo hi ×ˢ Ico (0 : ℝ) 1) =
      volume.restrict (Icc lo hi ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ico_eq_restrict_Icc]
  rw [hcell] at hlp
  exact hlp.mono_measure (Measure.restrict_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) le_rfl)

end WP.V5.Stage1.FermiCollar
