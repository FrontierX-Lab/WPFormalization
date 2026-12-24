import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.PhysicalAreaCellL2

/-! On the original finite radial period cell, ordinary L2 also gives L2
for the actual physical Fermi area. Endpoints are handled by exact null-line
measure equalities; no value or weak boundary condition is discarded. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem physical_finite_closed_cell_memLp (ell lo hi : ℝ) (hell : 0 < ell)
    (u : Plane → ℂ) (hu : MemLp u 2 (modeCellMeasure lo hi)) :
    MemLp u 2 ((physicalFermiArea ell).restrict (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) := by
  let M := max |lo| |hi|
  have hM : 0 ≤ M := (abs_nonneg lo).trans (le_max_left _ _)
  have hcell : (volume : Measure Plane).restrict (Icc lo hi ×ˢ Ico (0 : ℝ) 1) =
      modeCellMeasure lo hi := by
    unfold modeCellMeasure
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc]
  have hm : (physicalFermiArea ell).restrict (Icc lo hi ×ˢ Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal (ell * Real.cosh M) • modeCellMeasure lo hi := by
    unfold physicalFermiArea
    rw [restrict_withDensity (measurableSet_Icc.prod measurableSet_Ico), ← hcell,
      ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)] with p hp
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hell.le
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg hM]
    apply abs_le.mpr
    constructor
    · have h := neg_abs_le lo
      have hm' : |lo| ≤ M := le_max_left _ _
      linarith [hp.1.1]
    · have h := le_abs_self hi
      exact hp.1.2.trans (h.trans (le_max_right _ _))
  exact hu.of_measure_le_smul ENNReal.ofReal_ne_top hm

end WP.V5.Stage1.FermiCollar
