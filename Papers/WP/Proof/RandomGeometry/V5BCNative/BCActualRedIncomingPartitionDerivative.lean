import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualRedIncomingInverseAtHalf
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! The angle-zero angular coefficient series can be differentiated at
its actual strictly subcritical red-incoming argument. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology ENNReal

namespace WP.V5.Brownian.BC.CoefficientRoot

open WP WP.Analysis VertexRoot CriticalNormalization

private abbrev cf (n : ℕ) : ℝ := (treeCoefficient n 0).toReal

private theorem coeff_nonneg (n : ℕ) : 0 ≤ cf n := ENNReal.toReal_nonneg

private theorem critical_coefficient_term_uniform (n : ℕ) : xiCrit ^ n * cf n ≤ Fcrit 0 := by
  have h0 : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  have hSum := actual_critical_real_sum 0 h0
  rw [← hSum]
  exact (actual_critical_coefficient_summable 0 h0).le_tsum n (fun i _ => mul_nonneg
    (pow_nonneg criticalXi_native_pos.le i) (coeff_nonneg i))

private theorem summable_compact_redDerivative {R : ℝ} (hR : 0 < R) (hRc : R < xiCrit) :
    Summable (fun n : ℕ => (n : ℝ) * R ^ (n - 1) * cf n) := by
  have hq : ‖R / xiCrit‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hR.le criticalXi_native_pos.le)]
    exact (div_lt_one criticalXi_native_pos).mpr hRc
  let q := R / xiCrit
  have hA : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have hB := hA.mul_left (Fcrit 0 / R)
  apply hB.of_nonneg_of_le
  · exact fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR.le _))
      (coeff_nonneg n)
  · intro n
    cases n with
    | zero => simp
    | succ n =>
      have hCoef := critical_coefficient_term_uniform (n + 1)
      have hNN : 0 ≤ (((n + 1 : ℕ) : ℝ) * R ^ n) / xiCrit ^ (n + 1) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg (n + 1)) (pow_nonneg hR.le n))
          (pow_nonneg criticalXi_native_pos.le (n + 1))
      have hMul := mul_le_mul_of_nonneg_left hCoef hNN
      convert hMul using 1
      · rw [Nat.succ_sub_one]
        field_simp [criticalXi_native_pos.ne']
      · dsimp [q]
        rw [div_pow, pow_succ R]
        push_cast
        field_simp [hR.ne', criticalXi_native_pos.ne']

private theorem angleZero_coeff_series_sum_derivative {x : ℝ} (hx : x ∈ Ioo 0 xiCrit) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, z ^ n * cf n)
      (∑' n : ℕ, (n : ℝ) * x ^ (n - 1) * cf n) x := by
  obtain ⟨R, hxR, hRc⟩ := exists_between hx.2
  have hR : 0 < R := hx.1.trans hxR
  have h0 : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  have hSum0 := actualCellGerm_real_hasSum_critical_disk 0 h0 x
    (by simpa only [abs_of_nonneg hx.1.le] using hx.2)
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 R) (y₀ := x)
    (g := fun n z => z ^ n * cf n) (g' := fun n z => (n : ℝ) * z ^ (n - 1) * cf n)
    (summable_compact_redDerivative hR hRc) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · intro n z _
    exact (hasDerivAt_pow n z).mul_const (cf n)
  · intro n z hz
    have hnonneg : 0 ≤ (n : ℝ) * z ^ (n - 1) * cf n := by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1.le _)) (coeff_nonneg n)
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le _) (Nat.cast_nonneg n))
      (coeff_nonneg n)
  · exact ⟨hx.1, hxR⟩
  · simpa only [pow_zero, one_mul, mul_comm] using hSum0.summable
  · exact ⟨hx.1, hxR⟩

theorem actualRedIncoming_partition_derivative_summable :
    Summable (fun n : ℕ => (n : ℝ) * (ordinaryQ / 4) ^ (n - 1) *
      (treeCoefficient n 0).toReal) :=
  summable_compact_redDerivative ordinaryQ_quarter_mem_subcritical.1
    ordinaryQ_quarter_mem_subcritical.2

/-- Termwise first moment of the original angle-zero angular coefficients at
`ordinaryQ / 4`, identified with the derivative of the actual analytic inverse. -/
theorem actualRedIncoming_partition_derivative :
    (∑' n : ℕ, (n : ℝ) * (ordinaryQ / 4) ^ (n - 1) * (treeCoefficient n 0).toReal) =
      (J0 (firstJ₀Zero / 2))⁻¹ := by
  have h0 : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, Real.pi_pos⟩
  have hEq : (fun z : ℝ => ∑' n : ℕ, z ^ n * cf n) =ᶠ[𝓝 (ordinaryQ / 4)]
      scaledRealInverse := by
    filter_upwards [isOpen_Ioo.mem_nhds ordinaryQ_quarter_mem_subcritical] with z hz
    rw [actual_real_series_subcritical 0 h0 z ⟨hz.1.le, hz.2⟩]
    simp [markedReal, markedEntire_zero_angle]
  have hDeriv := angleZero_coeff_series_sum_derivative ordinaryQ_quarter_mem_subcritical
  exact (hDeriv.congr_of_eventuallyEq hEq.symm).unique
    scaledRealInverse_hasDerivAt_ordinaryQ_quarter

end WP.V5.Brownian.BC.CoefficientRoot
