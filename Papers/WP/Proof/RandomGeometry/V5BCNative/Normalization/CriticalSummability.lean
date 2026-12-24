import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.FiniteCoefficientPositivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalTreeMassBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Critical summability and the cell-series radius follow from the
finite angular-cell bound. The separate weighted coefficient estimate
uses the actual pointwise coefficient asymptotic. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP WP.Analysis CoefficientRoot Set Filter MeasureTheory
open scoped Topology ENNReal

lemma actual_weighted_coefficient_bound :
    ∃ A:ℝ, 0<A ∧ ∀ θ ∈ Ico 0 Real.pi,∀ N:ℕ,
      xiCrit^N*(treeCoefficient N θ).toReal ≤ A*(N:ℝ)^(-3/2:ℝ) := by
  obtain ⟨A,hA,hbound⟩:=actual_zero_coefficient_bound_of_limit (by
    have h:=actual_tree_coefficient_limit 0 ⟨le_rfl,Real.pi_pos⟩
    have hH:H 0=1:=by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
    simpa only [hH,one_mul] using h)
  refine ⟨A,hA,?_⟩
  intro θ hθ N
  by_cases hN:N=0
  · subst N
    simp only [native_coefficient_zero,ENNReal.toReal_zero,mul_zero]
    positivity
  · exact (mul_le_mul_of_nonneg_left
      (actual_treeCoefficient_real_incoming_le N 0 θ le_rfl hθ.1)
      (pow_nonneg criticalXi_native_pos.le _)).trans (hbound N (Nat.pos_of_ne_zero hN))

lemma actual_critical_coefficient_summable (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    Summable (fun N : ℕ => xiCrit^N * (treeCoefficient N θ).toReal) := by
  have hFin : (∑' N : ℕ, ENNReal.ofReal xiCrit ^ N * treeCoefficient N θ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (actual_critical_treeSeries_le_fixed_point θ hθ)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal criticalXi_native_pos.le] using
    ENNReal.summable_toReal hFin

lemma actual_critical_cell_radius (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    ENNReal.ofReal xiCrit ≤ (cellPowerSeries θ).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal criticalXi_native_pos.le]
  apply FormalMultilinearSeries.le_radius_of_bound _ (Fcrit θ)
  intro N
  rw [cellPowerSeries,FormalMultilinearSeries.ofScalars_norm]
  change ‖((treeCoefficient N θ).toReal:ℂ)‖*xiCrit^N ≤ Fcrit θ
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,mul_comm]
  have hTerm : ENNReal.ofReal xiCrit ^ N * treeCoefficient N θ ≤ ENNReal.ofReal (Fcrit θ) :=
    (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal xiCrit ^ n * treeCoefficient n θ) N).trans
      (actual_critical_treeSeries_le_fixed_point θ hθ)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTerm
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal criticalXi_native_pos.le,
    ENNReal.toReal_ofReal (criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩).le] at hReal
  exact hReal

lemma actualCellGerm_analytic_critical_disk (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (z:ℂ) (hz:‖z‖<xiCrit) : AnalyticAt ℂ (actualCellGerm θ) z := by
  apply ((cellPowerSeries θ).hasFPowerSeriesOnBall (cellPowerSeries_radius_pos θ)).analyticAt_of_mem
  rw [Metric.mem_eball,edist_dist,dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff criticalXi_native_pos).mpr hz)
    (actual_critical_cell_radius θ hθ)

lemma actualCellGerm_real_hasSum_critical_disk (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (x:ℝ) (hx:|x|<xiCrit) :
    HasSum (fun N:ℕ=>xiCrit^0*(treeCoefficient N θ).toReal*x^N)
      (actualCellGerm θ (x:ℂ)).re := by
  have hmem:(x:ℂ) ∈ Metric.eball (0:ℂ) (cellPowerSeries θ).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff criticalXi_native_pos).mpr hx)
      (actual_critical_cell_radius θ hθ)
  have hs:HasSum (fun N:ℕ=>((treeCoefficient N θ).toReal:ℂ)*(x:ℂ)^N)
      (actualCellGerm θ (x:ℂ)) := by
    simpa only [actualCellGerm,cellPowerSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
      (cellPowerSeries θ).hasSum hmem
  have hr:=hs.mapL Complex.reCLM
  simpa only [pow_zero,one_mul,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re] using hr

lemma actual_critical_real_series_continuous (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    ContinuousOn (fun x:ℝ=>∑' N:ℕ,x^N*(treeCoefficient N θ).toReal) (Icc 0 xiCrit) := by
  apply continuousOn_tsum (fun N=>by fun_prop)
    (actual_critical_coefficient_summable θ hθ)
  intro N x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 N) ENNReal.toReal_nonneg

end WP.V5.Brownian.BC.CriticalNormalization
