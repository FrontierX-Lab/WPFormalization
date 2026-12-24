import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCellBesselIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.AnalyticCoefficientLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.SizeBoundFromZeroLimit

/-! The ORIGINAL full BC coefficient-root conjunction, with the actual finite
cells and critical tree measure. The sole deferred ordinary input is the
reviewed universal singular-inverse/composition transfer. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma actual_tree_coefficient_limit (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    Tendsto (fun N:ℕ=>xiCrit^N*(treeCoefficient N θ).toReal/
      (H θ*coefficientConstant*(N:ℝ)^(-3/2:ℝ))) atTop (𝓝 1) := by
  have ht:=analytic_marked_coefficient_limit θ hθ
  simp_rw [←actual_cell_marked_coefficient θ hθ] at ht
  have hr:=Complex.continuous_re.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,
    Complex.ofReal_re,Complex.one_re] using hr

theorem actual_tree_coefficient_asymptotic_and_uniform_bound :
    (∀ θ ∈ Ico 0 Real.pi,
      Filter.Tendsto (fun N:ℕ=>
        xiCrit^N*(treeCoefficient N θ).toReal/
          (H θ*coefficientConstant*(N:ℝ)^(-3/2:ℝ)))
        Filter.atTop (nhds 1)) ∧
    ∃ C:ℝ,0<C ∧ ∀ θ ∈ Ico 0 Real.pi,∀ m:ℕ,0 < m→
      (criticalTreeMeasure θ).real {t | t.1.numLeaves+1=m} ≤
        C*(m:ℝ)^(-3/2:ℝ) := by
  refine ⟨actual_tree_coefficient_limit,actual_total_size_bound_of_zero_limit ?_⟩
  have h:=actual_tree_coefficient_limit 0 ⟨le_rfl,Real.pi_pos⟩
  have hH:H 0=1:=by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
  simpa only [hH,one_mul] using h

end WP.V5.Brownian.BC.CoefficientRoot
