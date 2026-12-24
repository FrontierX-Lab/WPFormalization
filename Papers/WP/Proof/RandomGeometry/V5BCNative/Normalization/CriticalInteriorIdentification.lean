import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSummability
import Papers.WP.Proof.Analysis.PositiveAnalyticEGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Real analytic continuation identifies the SAME actual cell series on the
whole positive subcritical interval, not merely its initial germ. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP WP.Analysis CoefficientRoot Set Filter MeasureTheory
open scoped Topology

lemma scaledRealInverse_analytic_interior (x:ℝ) (hx:x ∈ Ico 0 xiCrit) :
    AnalyticAt ℝ scaledRealInverse x := by
  have harg:Real.pi^2*x ∈ Ico 0 xCritical := by
    refine ⟨mul_nonneg (sq_nonneg _) hx.1,?_⟩
    have hmul:=mul_lt_mul_of_pos_left hx.2 (sq_pos_of_pos Real.pi_pos)
    have he:Real.pi^2*xiCrit=xCritical:=by rw [←criticalXi_eq_native,WP.V5.BC.criticalXi];field_simp
    exact hmul.trans_eq he
  exact ((inverseY_analyticAt_interior _ harg).comp
    (analyticAt_const.mul analyticAt_id)).div_const

lemma markedReal_analytic (θ y:ℝ) : AnalyticAt ℝ (markedReal θ) y :=
  real_restriction_analyticAt (markedEntire θ) y (markedEntire_entire θ |>.analyticAt y)

lemma actual_cell_real_eq_on_subcritical (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    EqOn (fun x:ℝ=>(actualCellGerm θ (x:ℂ)).re)
      (fun x:ℝ=>markedReal θ (scaledRealInverse x)) (Ico 0 xiCrit) := by
  have hf:AnalyticOnNhd ℝ (fun x:ℝ=>(actualCellGerm θ (x:ℂ)).re) (Ico 0 xiCrit) := by
    intro x hx
    apply real_restriction_analyticAt
    apply actualCellGerm_analytic_critical_disk θ hθ
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hg:AnalyticOnNhd ℝ (fun x:ℝ=>markedReal θ (scaledRealInverse x)) (Ico 0 xiCrit) := by
    intro x hx
    exact (markedReal_analytic θ _).comp (scaledRealInverse_analytic_interior x hx)
  have he:∀ᶠ x:ℝ in 𝓝[>] 0,
      (actualCellGerm θ (x:ℂ)).re=markedReal θ (scaledRealInverse x) := by
    filter_upwards [actual_cell_family_real_right,actualInverseGerm_real_right] with x hx hy
    rw [hx θ hθ,hy.1]
    rfl
  have ht:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ne_of_gt (hx:0<x)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ico
    ⟨le_rfl,criticalXi_native_pos⟩ (ht.frequently he.frequently)

lemma actual_real_series_subcritical (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (x:ℝ) (hx:x ∈ Ico 0 xiCrit) :
    (∑' N:ℕ,x^N*(treeCoefficient N θ).toReal)=markedReal θ (scaledRealInverse x) := by
  have hs:=actualCellGerm_real_hasSum_critical_disk θ hθ x
    (by rw [abs_of_nonneg hx.1];exact hx.2)
  simpa only [pow_zero,one_mul,mul_comm] using hs.tsum_eq.trans (actual_cell_real_eq_on_subcritical θ hθ hx)

end WP.V5.Brownian.BC.CriticalNormalization
