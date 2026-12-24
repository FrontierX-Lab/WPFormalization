import Papers.WP.Proof.Geometry.ActualModifiedArea.MassNorm

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModifiedArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Literal flat-model mass lower bound, fixed before EVERY surface and
cusp count. Its two powers are the original conformal area density. -/
def capLowerMass : ℝ := ((2 * Real.sinh normInnerCut) * Real.exp (-6 * Real.pi))^2

lemma capLowerMass_positive : 0 < capLowerMass := by
  exact sq_pos_of_pos (mul_pos
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr normInnerCut_pos)) (Real.exp_pos _))

lemma flat_density_lower (b u : ℝ) (hb : 0 < b) (hu : u ∈ Ioo (2 : ℝ) 3) :
    (b * Real.exp (-6 * Real.pi))^2 ≤ (CuspDisk.density b u)^2 := by
  rw [CuspDisk.density_eq_flat hb hu.1.le]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_pos, hu.2]

/-- Positive flat area is proved by an actual full period-one strip
2<u<3 in the ORIGINAL cusp parameter measure. -/
theorem original_cusp_parameter_area_positive :
    ENNReal.ofReal capLowerMass ≤ cuspParameterMeasure normInnerCut univ := by
  let Q : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioo (2 : ℝ) 3
  let S := parameterStrip normInnerCut (uniformHeight normInnerCut)
  have hQS : Q ⊆ S := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    linarith [hp.2.1]
  have hQvol : volume Q = (1 : ℝ≥0∞) := by
    change (volume.prod volume) (Ico (0:ℝ) 1 ×ˢ Ioo (2:ℝ) 3)=1
    rw [Measure.prod_prod]
    norm_num
  rw [cuspParameterMeasure, Measure.restrict_apply_univ,
    withDensity_apply _ (parameterStrip_measurable _ _)]
  calc
    _ = ∫⁻ _p in Q, ENNReal.ofReal capLowerMass := by simp [hQvol]
    _ ≤ ∫⁻ p in Q, ENNReal.ofReal ((CuspDisk.density (2 * Real.sinh normInnerCut) p.2)^2) := by
      apply setLIntegral_mono' (measurableSet_Ico.prod measurableSet_Ioo)
      intro p hp
      exact ENNReal.ofReal_le_ofReal (flat_density_lower _ _
        (by positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]) hp.2)
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hQS le_rfl) le_rfl

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

lemma original_cusp_area_positive (j : Fin C.atlas.count) :
    ENNReal.ofReal capLowerMass ≤ cuspMeasure C j normInnerCut univ := by
  rw [cuspMeasure, Measure.map_apply (projectedPhysical_measurable C j _) MeasurableSet.univ,
    Set.preimage_univ]
  exact original_cusp_parameter_area_positive

/-- ONE explicit c>0 BEFORE ALL original sources and cusp counts: the
actual cap-plus-collar area dominates c*n, including n=0. This is not a
pointwise upper-area assumption or a Gauss--Bonnet substitution. -/
theorem modified_area_lower_cusps :
    ENNReal.ofReal (capLowerMass * (n : ℝ)) ≤ filledModifiedMeasure C univ := by
  have hc : C.atlas.count = n := by
    have h := Fintype.card_congr C.labels
    simpa only [Fintype.card_fin] using h.symm
  rw [filled_modified_mass]
  have hsum : (C.atlas.count : ℝ≥0∞) * ENNReal.ofReal capLowerMass ≤
      ∑ j : Fin C.atlas.count, cuspMeasure C j normInnerCut univ := by
    calc
      _ = ∑ _j : Fin C.atlas.count, ENNReal.ofReal capLowerMass := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => original_cusp_area_positive C j)
  have hle : (∑ j : Fin C.atlas.count, cuspMeasure C j normInnerCut) ≤ modifiedOldMeasure C :=
    (le_add_of_nonneg_left bot_le).trans (original_cusp_measure_le_modified C)
  have hmass := hle univ
  simp only [Measure.finsetSum_apply] at hmass
  have h := hsum.trans hmass
  rw [hc] at h
  simpa only [ENNReal.ofReal_mul capLowerMass_positive.le, ENNReal.ofReal_natCast, mul_comm] using h
end WP.V5.Spectral.ModifiedArea
