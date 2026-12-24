import Papers.WP.Proof.Analysis.ZCriticalScale
import Papers.WP.Proof.Analysis.CriticalCuspCoordinates

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter Asymptotics Analysis
open scoped Topology

lemma critical_cusp_difference_ratio :
    Tendsto (fun Y : ℝ => (1 - XR Y / xCritical) / (y₀ - Y)^2)
      (𝓝[<] y₀) (𝓝 ((criticalB / 2) / xCritical)) := by
  obtain ⟨B,hB,hB0,he⟩ := criticalXDifference_factor
  have ht := (hB.continuousAt.tendsto.comp deltaCoordinate_tendsto).div_const xCritical
  rw [hB0] at ht
  apply ht.congr'
  filter_upwards [deltaCoordinate_tendsto.eventually he,self_mem_nhdsWithin] with Y hfactor hY
  have hδ : y₀ - Y ≠ 0 := (sub_pos.mpr hY).ne'
  have hxc := xCritical_pos_parameter.ne'
  dsimp only [Function.comp_def]
  dsimp only [criticalXDifference] at hfactor
  rw [sub_sub_cancel] at hfactor
  have hnorm : 1 - XR Y / xCritical = (y₀ - Y)^2 * (B (y₀ - Y) / xCritical) := by
    field_simp
    nlinarith [hfactor]
  rw [hnorm,mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ)]

lemma power_quotient_identity (v ε δ q : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    v / Real.rpow ε q =
      (v / Real.rpow δ (2*q)) / Real.rpow (ε / δ^2) q := by
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow hε.le (sq_nonneg δ)]
  have hp : (δ^2 : ℝ)^q = δ^(2*q) := by
    rw [Real.rpow_mul hδ.le,Real.rpow_two]
  rw [hp]
  field_simp

lemma critical_root_cusp_ratio :
    Tendsto (fun Y : ℝ => r Y / Real.rpow (1 - XR Y / xCritical) (1/2 : ℝ))
      (𝓝[<] y₀) (𝓝 (3 / Real.rpow ((criticalB / 2) / xCritical) (1/2 : ℝ))) := by
  have hk : 0 < (criticalB / 2) / xCritical := by positivity [criticalB_pos,xCritical_pos_parameter]
  have ht := r_div_delta_tendsto_critical.div
    (critical_cusp_difference_ratio.rpow_const (Or.inl hk.ne') (p := (1/2 : ℝ)))
    (Real.rpow_pos_of_pos hk _).ne'
  simp only [Real.rpow_eq_pow] at ht ⊢
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with Y hY
  have hX : XR Y < xCritical := XR_strictMonoOn (mem_Iic.mpr hY.le) (mem_Iic.mpr le_rfl) hY
  have hε : 0 < 1 - XR Y / xCritical := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hX)
  have he := power_quotient_identity (r Y) (1 - XR Y / xCritical) (y₀ - Y) (1/2) hε (sub_pos.mpr hY)
  norm_num only [show (2 : ℝ) * (1/2) = 1 by norm_num, Real.rpow_eq_pow,Real.rpow_one] at he
  exact he.symm

lemma critical_action_cusp_ratio :
    Tendsto (fun Y : ℝ => Z Y / Real.rpow (1 - XR Y / xCritical) (5/4 : ℝ))
      (𝓝[<] y₀)
      (𝓝 (((2/15 : ℝ) * criticalB * Real.rpow 3 (3/2 : ℝ)) /
        Real.rpow ((criticalB / 2) / xCritical) (5/4 : ℝ))) := by
  have hk : 0 < (criticalB / 2) / xCritical := by positivity [criticalB_pos,xCritical_pos_parameter]
  have ht := Z_scaled_tendsto_critical.div
    (critical_cusp_difference_ratio.rpow_const (Or.inl hk.ne') (p := (5/4 : ℝ)))
    (Real.rpow_pos_of_pos hk _).ne'
  simp only [Real.rpow_eq_pow] at ht ⊢
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with Y hY
  have hX : XR Y < xCritical := XR_strictMonoOn (mem_Iic.mpr hY.le) (mem_Iic.mpr le_rfl) hY
  have hε : 0 < 1 - XR Y / xCritical := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hX)
  have he := power_quotient_identity (Z Y) (1 - XR Y / xCritical) (y₀ - Y) (5/4) hε (sub_pos.mpr hY)
  norm_num only [show (2 : ℝ) * (5/4) = 5/2 by norm_num,Real.rpow_eq_pow] at he
  exact he.symm

end WP.V5.Stage1.CuspEndpoint
