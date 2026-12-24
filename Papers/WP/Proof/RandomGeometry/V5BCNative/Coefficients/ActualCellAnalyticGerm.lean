import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellCatalanBounds
import Papers.WP.Proof.Analysis.PositiveAnalyticEGF

/-! The actual finite-cell coefficients have a genuine complex analytic germ.
It is built directly from those coefficients, not from an assumed inverse
model, and its full Taylor coefficients are identified. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory
open scoped Topology ENNReal

def cellSeriesRadius : ℝ := (4*Real.pi^2)⁻¹

def cellPowerSeries (θ:ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun N:ℕ=>((treeCoefficient N θ).toReal:ℂ))

def actualCellGerm (θ:ℝ) : ℂ→ℂ := (cellPowerSeries θ).sum

lemma cellSeriesRadius_pos : 0<cellSeriesRadius := by unfold cellSeriesRadius;positivity

lemma native_coefficient_zero (θ:ℝ) : treeCoefficient 0 θ=0 := by
  rw [←actual_treeCoefficient_dictionary]
  exact WP.V5.BC.treeCoefficient_zero θ

lemma actual_cell_series_radius (θ:ℝ) :
    ENNReal.ofReal cellSeriesRadius ≤ (cellPowerSeries θ).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal cellSeriesRadius_pos.le]
  apply FormalMultilinearSeries.le_radius_of_bound _ cellSeriesRadius
  intro N
  rw [cellPowerSeries,FormalMultilinearSeries.ofScalars_norm]
  change ‖((treeCoefficient N θ).toReal:ℂ)‖*cellSeriesRadius^N ≤ cellSeriesRadius
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  cases N with
  | zero => simp only [native_coefficient_zero,ENNReal.toReal_zero,zero_mul];exact cellSeriesRadius_pos.le
  | succ n =>
    calc
      _ ≤ (4*Real.pi^2)^n*cellSeriesRadius^(n+1) :=
        mul_le_mul_of_nonneg_right (actual_coefficient_real_exponential_bound n θ)
          (pow_nonneg cellSeriesRadius_pos.le _)
      _ = cellSeriesRadius := by
        rw [pow_succ cellSeriesRadius n,←mul_assoc,←mul_pow]
        simp only [cellSeriesRadius,mul_inv_cancel₀ (by positivity : (4*Real.pi^2:ℝ)≠0),one_pow,one_mul]

lemma cellPowerSeries_radius_pos (θ:ℝ) : 0<(cellPowerSeries θ).radius :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr cellSeriesRadius_pos) (actual_cell_series_radius θ)

lemma actualCellGerm_analytic (θ:ℝ) (z:ℂ) (hz:‖z‖<cellSeriesRadius) :
    AnalyticAt ℂ (actualCellGerm θ) z := by
  apply ((cellPowerSeries θ).hasFPowerSeriesOnBall (cellPowerSeries_radius_pos θ)).analyticAt_of_mem
  rw [Metric.mem_eball,edist_dist,dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff cellSeriesRadius_pos).mpr hz)
    (actual_cell_series_radius θ)

lemma actualCellGerm_hasSum (θ:ℝ) (z:ℂ) (hz:‖z‖<cellSeriesRadius) :
    HasSum (fun N:ℕ=>((treeCoefficient N θ).toReal:ℂ)*z^N) (actualCellGerm θ z) := by
  have hmem:z ∈ Metric.eball (0:ℂ) (cellPowerSeries θ).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff cellSeriesRadius_pos).mpr hz)
      (actual_cell_series_radius θ)
  simpa only [actualCellGerm,cellPowerSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
    (cellPowerSeries θ).hasSum hmem

lemma actualCellGerm_coeff (θ:ℝ) (N:ℕ) :
    WP.coeff (actualCellGerm θ) N=((treeCoefficient N θ).toReal:ℂ) := by
  have hf:=((cellPowerSeries θ).hasFPowerSeriesOnBall (cellPowerSeries_radius_pos θ)).factorial_smul (1:ℂ) N
  rw [←iteratedDeriv_eq_iteratedFDeriv] at hf
  have hd:iteratedDeriv N (actualCellGerm θ) 0=
      (N.factorial:ℂ)*((treeCoefficient N θ).toReal:ℂ) := by
    simpa only [actualCellGerm,cellPowerSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,nsmul_eq_mul,
      one_pow,mul_one] using hf.symm
  unfold WP.coeff
  rw [hd]
  have hn:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  field_simp [hn]

lemma actualCellGerm_real_hasSum (θ x:ℝ) (hx:|x|<cellSeriesRadius) :
    HasSum (fun N:ℕ=>(treeCoefficient N θ).toReal*x^N) (actualCellGerm θ (x:ℂ)).re := by
  have hs:=actualCellGerm_hasSum θ (x:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)
  have hr:=hs.mapL Complex.reCLM
  simpa only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re] using hr

lemma actualCellGerm_real (θ x:ℝ) (hx:|x|<cellSeriesRadius) :
    actualCellGerm θ (x:ℂ)=((actualCellGerm θ (x:ℂ)).re:ℂ) := by
  have hs:=actualCellGerm_hasSum θ (x:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)
  have hi:=hs.mapL Complex.imCLM
  simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.imCLM_apply,Complex.ofReal_im] at hi
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (hasSum_zero.unique hi).symm

lemma actualCellGerm_native_series (θ x:ℝ) (hx:0 ≤ x) (hxR:x<cellSeriesRadius) :
    ENNReal.ofReal (actualCellGerm θ (x:ℂ)).re=treeSeries x θ := by
  have hs:=actualCellGerm_real_hasSum θ x (by rw [abs_of_nonneg hx];exact hxR)
  rw [←hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun N=>mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx N)) hs.summable]
  unfold treeSeries
  apply tsum_congr
  intro N
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (actual_treeCoefficient_finite N θ),
    ENNReal.ofReal_pow hx]
  exact mul_comm _ _

end WP.V5.Brownian.BC.CoefficientRoot
