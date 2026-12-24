import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryBesselFugacity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringRealTilt

/-! Comparing the original offspring generating function at the actual
subcritical angular tree mass identifies its quadratic coefficient. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP WP.Analysis VertexRoot CoefficientRoot

private abbrev blackFugacity (y : ℝ) : ℝ := halfPartitionAt y / ordinaryQ
private abbrev blackSlope : ℝ := H (Real.pi / 2) / Real.pi^2 / ordinaryQ
private abbrev variance : ℝ := ∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement

private theorem blackSlope_pos : 0 < blackSlope := by
  have hθ : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
  exact div_pos (div_pos (criticalH_native_pos _ hθ) (sq_pos_of_pos Real.pi_pos))
    NativeQ.ordinaryQ_pos

private theorem blackFugacity_slope_tendsto :
    Tendsto (fun y : ℝ => (blackFugacity y - 1) / (y - y₀)) (𝓝[<] y₀) (𝓝 blackSlope) := by
  have hDer : HasDerivAt blackFugacity blackSlope y₀ :=
    halfPartitionAt_hasDerivAt_critical.div_const ordinaryQ
  have h := hDer.tendsto_slope.mono_left (nhdsLT_le_nhdsNE y₀)
  have hOne : blackFugacity y₀ = 1 := by
    change halfPartitionAt y₀ / ordinaryQ = 1
    rw [halfPartitionAt_critical, div_self NativeQ.ordinaryQ_pos.ne']
  have hEq : slope blackFugacity y₀ = (fun y : ℝ => (blackFugacity y - 1) / (y - y₀)) := by
    funext y
    rw [slope_def_field, hOne]
  rwa [hEq] at h

private theorem original_critical_variance_ratio :
    variance / 2 = (xiCrit / (2 * y₀) / xiCrit) / blackSlope^2 * actualBCMarkedRedMean := by
  let F (y : ℝ) := (originalOrdinaryOffspringPgf (blackFugacity y) - blackFugacity y) /
    (blackFugacity y - 1)^2
  let L (y : ℝ) := (xiCrit - leafFugacityAt y) / (y - y₀)^2 / xiCrit
  let S (y : ℝ) := (blackFugacity y - 1) / (y - y₀)
  have hV : Tendsto F (𝓝[<] y₀) (𝓝 (variance / 2)) :=
    originalOrdinaryOffspringPgf_quadratic_limit.comp normalizedHalfPartitionAt_tendsto_left
  have hL : Tendsto L (𝓝[<] y₀) (𝓝 (xiCrit / (2 * y₀) / xiCrit)) :=
    leafFugacityAt_critical_loss_tendsto.div_const xiCrit
  have hS : Tendsto S (𝓝[<] y₀) (𝓝 blackSlope) := blackFugacity_slope_tendsto
  have hR := originalOrdinaryRedOffspringPgf_tendsto.comp normalizedHalfPartitionAt_tendsto_left
  have hNative := (hL.div (hS.pow 2) (pow_ne_zero _ blackSlope_pos.ne')).mul hR
  have hEq : (fun y => L y / (S y)^2 * originalOrdinaryRedOffspringPgf (blackFugacity y))
      =ᶠ[𝓝[<] y₀] F := by
    filter_upwards [(eventually_gt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy₀ hy₁
    have hy : y ∈ Ioo 0 y₀ := ⟨hy₀, hy₁⟩
    have hP := halfPartitionAt_subcritical hy
    have hId := originalOrdinaryOffspringPgf_subcritical_identity (leafFugacityAt y)
      (halfPartitionAt y) (leafFugacityAt_subcritical hy).1.le ⟨hP.1.le, hP.2.le⟩
      (ordinaryHalfPartition_leafFugacityAt hy)
    have hyN : y - y₀ ≠ 0 := sub_ne_zero.mpr hy.2.ne
    have hsN : blackFugacity y - 1 ≠ 0 := sub_ne_zero.mpr
      ((div_lt_one NativeQ.ordinaryQ_pos).mpr hP.2).ne
    change L y / (S y)^2 * originalOrdinaryRedOffspringPgf (blackFugacity y) = F y
    change originalOrdinaryOffspringPgf (blackFugacity y) - blackFugacity y = _ at hId
    dsimp only [F, L, S]
    rw [hId]
    field_simp [hyN, hsN, criticalXi_native_pos.ne']
  exact tendsto_nhds_unique hV (hNative.congr' hEq)

/-- Exact variance of the genuine black offspring distribution in the
original angular decomposition. -/
theorem actualBCOffspringIncrement_second_moment_eq_bessel :
    (∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement) =
      2 * J1 (firstJ₀Zero / 2) * J1 firstJ₀Zero / (J0 (firstJ₀Zero / 2))^3 := by
  have hHalf : H (Real.pi / 2) = J0 (firstJ₀Zero / 2) := by
    rw [H, show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
  have hQ : ordinaryQ = firstJ₀Zero / Real.pi^2 * J1 (firstJ₀Zero / 2) := by
    rw [ordinaryQ, Fcrit, ite_eq_right (half_pos Real.pi_pos).ne',
      show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
    field_simp [Real.pi_ne_zero]
  have hJ : 0 < J1 (firstJ₀Zero / 2) :=
    AnalyticClosure.actual_J1_pos_to_firstZero _
      ⟨half_pos firstJ0Zero_pos, (half_lt_self firstJ0Zero_pos).le⟩
  have hH : 0 < J0 (firstJ₀Zero / 2) := hHalf ▸ criticalH_native_pos (Real.pi / 2)
    ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
  have h := original_critical_variance_ratio
  rw [actualBCMarkedRedMean_eq_bessel] at h
  have hAlgebra : (xiCrit / (2 * y₀) / xiCrit) / blackSlope^2 *
      (J1 firstJ₀Zero / (2 * J1 (firstJ₀Zero / 2) * J0 (firstJ₀Zero / 2))) =
        (2 * J1 (firstJ₀Zero / 2) * J1 firstJ₀Zero / (J0 (firstJ₀Zero / 2))^3) / 2 := by
    dsimp only [blackSlope]
    rw [hQ, hHalf, y₀_eq_firstJ0Zero]
    field_simp [Real.pi_ne_zero, criticalXi_native_pos.ne', firstJ0Zero_pos.ne', hJ.ne', hH.ne']
    ring
  rw [hAlgebra] at h
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
