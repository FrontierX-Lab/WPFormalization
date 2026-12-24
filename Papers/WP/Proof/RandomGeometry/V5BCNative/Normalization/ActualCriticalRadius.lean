import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSummability
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact convergence radius of the SAME actual cell coefficient series.
The upper bound follows from its proved nonzero n^(-3/2) asymptotic, rather
than assuming a singularity or a model-to-series identification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP WP.Analysis CoefficientRoot Set Filter MeasureTheory
open scoped Topology ENNReal

lemma actual_critical_cell_radius_le (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    (cellPowerSeries θ).radius ≤ ENNReal.ofReal xiCrit := by
  by_contra hn
  have hr:ENNReal.ofReal xiCrit<(cellPowerSeries θ).radius:=lt_of_not_ge hn
  rw [ENNReal.ofReal_eq_coe_nnreal criticalXi_native_pos.le] at hr
  obtain ⟨a,ha,C,hC,hbound⟩:=(cellPowerSeries θ).norm_mul_pow_le_mul_pow_of_lt_radius hr
  let K:ℝ:=H θ*coefficientConstant
  have hK:0<K:=mul_pos (criticalH_native_pos θ hθ) coefficientConstant_positive
  have hl:Tendsto (fun n:ℕ=>xiCrit^n*(treeCoefficient n θ).toReal/
      (K*(n:ℝ)^(-3/2:ℝ))) atTop (𝓝 1):=actual_tree_coefficient_limit θ hθ
  have hzero:Tendsto (fun n:ℕ=>xiCrit^n*(treeCoefficient n θ).toReal/
      (K*(n:ℝ)^(-3/2:ℝ))) atTop (𝓝 0) := by
    have hz:Tendsto (fun n:ℕ=>(C/K)*((n:ℝ)^2*a^n)) atTop (𝓝 0):=by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 2 ha.1.le ha.2).const_mul (C/K)
    apply squeeze_zero' ?_ ?_ hz
    · filter_upwards with n
      exact div_nonneg (mul_nonneg (pow_nonneg criticalXi_native_pos.le _) ENNReal.toReal_nonneg)
        (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
      have hb:=hbound n
      rw [cellPowerSeries,FormalMultilinearSeries.ofScalars_norm] at hb
      change ‖((treeCoefficient n θ).toReal:ℂ)‖*xiCrit^n≤C*a^n at hb
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,mul_comm] at hb
      have hp:(n:ℝ)^(3/2:ℝ)≤(n:ℝ)^2 := by
        have h:=Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3/2:ℝ)≤2)
        simpa using h
      have he:xiCrit^n*(treeCoefficient n θ).toReal/(K*(n:ℝ)^(-3/2:ℝ))=
          (xiCrit^n*(treeCoefficient n θ).toReal)*(n:ℝ)^(3/2:ℝ)/K := by
        rw [show (-3/2:ℝ)=-(3/2:ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg n)]
        field_simp
      rw [he]
      calc
        _≤(C*a^n)*(n:ℝ)^2/K := div_le_div_of_nonneg_right
          (mul_le_mul hb hp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hC.le (pow_nonneg ha.1.le _))) hK.le
        _=(C/K)*((n:ℝ)^2*a^n):=by ring
  have h:=tendsto_nhds_unique hl hzero
  norm_num at h

theorem actual_critical_cell_radius_eq (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    (cellPowerSeries θ).radius=ENNReal.ofReal xiCrit :=
  le_antisymm (actual_critical_cell_radius_le θ hθ) (actual_critical_cell_radius θ hθ)

end WP.V5.Brownian.BC.CriticalNormalization
