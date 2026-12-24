import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentSeries
import Papers.WP.Proof.Volumes.CriticalPuiseux
import Papers.WP.Proof.HigherOrder.V5CriticalUnitBigO

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.HigherOrder.V5
open scoped Topology

/-- The literal critical deficit approaches zero from the positive side. -/
theorem critical_deficit_tendsto_right :
    Tendsto (fun x : ℝ => 1-x/xCritical) (𝓝[<] xCritical) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] xCritical) (𝓝 1)).sub
      ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const xCritical)
    simpa only [div_self Analysis.critical_x_pos.ne',sub_self,id_eq] using ht
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx)

/-- The genuine universal V singularity from the existing proved fold
coordinate. The constant c is the existing CriticalFoldData value. -/
theorem sqrt_deficit_universalV (P : PsiTheory) (d : Analysis.CriticalFoldData) :
    Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)*markedF P 0 3 x)
      (𝓝[<] xCritical) (𝓝 d.c⁻¹) := by
  have hroot : Tendsto (fun x : ℝ => ((Real.sqrt (1-x/xCritical) : ℝ) : ℂ))
      (𝓝[<] xCritical) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp critical_sqrt_tendsto_zero
  have hXi := d.Xi_analytic.continuousAt.tendsto.comp hroot
  rw [d.Xi_zero] at hXi
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (d.c : ℂ)⁻¹) (𝓝[<] xCritical) (𝓝 ((d.c : ℂ)⁻¹))).mul hXi)
  simp only [mul_one,← Complex.ofReal_inv,Complex.ofReal_re] at ht
  apply ht.congr'
  filter_upwards [critical_deficit_tendsto_right.eventually (d.universalV_real_puiseux P),
      self_mem_nhdsWithin] with x hx hxc
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hxc)
  have hrootne : (((Real.sqrt (1-x/xCritical) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hε).ne'
  have hxray : xCritical*(1-(1-x/xCritical))=x := by field_simp [Analysis.critical_x_pos.ne'];ring
  rw [hxray] at hx
  have he : ((d.c : ℂ)⁻¹*d.Ξ (((Real.sqrt (1-x/xCritical) : ℝ) : ℂ))) =
      (((Real.sqrt (1-x/xCritical) : ℝ) : ℂ))*universalV P (x : ℂ) := by
    rw [hx]
    field_simp [hrootne]
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_inv]
  change (((d.c : ℂ)⁻¹*d.Ξ (((Real.sqrt (1-x/xCritical) : ℝ) : ℂ))).re) = _
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,universalV,markedF]

/-- Total unweighted planar mass has its actual finite critical limit. -/
theorem planar_total_weight_tendsto_critical (P : PsiTheory) :
    Tendsto (generalPlanarTotalWeight P) (𝓝[<] xCritical)
      (𝓝 (generalPlanarTotalWeight P xCritical)) := by
  apply (general_planar_total_weight_continuousOn P xCritical ⟨Analysis.critical_x_pos.le,le_rfl⟩).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxp
  exact ⟨hxp.le,hx.le⟩

/-- The actual genus-zero second derivative is the inverse branch. -/
theorem planar_second_tendsto_critical (P : PsiTheory) :
    Tendsto (markedF P 0 2) (𝓝[<] xCritical) (𝓝 y₀) := by
  apply Analysis.inverseY_tendsto_critical_left.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxp
  have he := congrArg Complex.re (PositiveConvolution.planarInverse_ofReal P x ⟨hxp.le,hx⟩)
  simpa only [PositiveConvolution.planarInverse,markedF,Complex.ofReal_re] using he.symm

/-- Original M2 has the genuine critical leading term 2/c. This uses its
proved volume-series identity and the existing fold Puiseux, not model
variance, spectral data, or a new asymptotic assumption. -/
theorem sqrt_deficit_momentTwo (P : PsiTheory) (d : Analysis.CriticalFoldData) :
    Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)*areaMoment P 2 x)
      (𝓝[<] xCritical) (𝓝 (2/d.c)) := by
  have hv := (sqrt_deficit_universalV P d).const_mul 2
  have hy := (critical_sqrt_tendsto_zero.mul
    ((planar_second_tendsto_critical P).div (tendsto_id.mono_left nhdsWithin_le_nhds) Analysis.critical_x_pos.ne')).const_mul 2
  have hw := critical_sqrt_tendsto_zero.mul (planar_total_weight_tendsto_critical P)
  have ht := (hv.sub hy).add hw
  simp only [zero_mul,mul_zero,sub_zero,add_zero,div_eq_mul_inv] at ht ⊢
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxp
  rw [momentTwo_generating_identity P x ⟨hxp,hx⟩,
    ← general_planar_total_weight_eq_phi_first P x ⟨hxp,hx⟩]
  simp only [Pi.mul_apply,Pi.inv_apply,id_eq]
  ring

#print axioms critical_deficit_tendsto_right
#print axioms sqrt_deficit_universalV
#print axioms planar_total_weight_tendsto_critical
#print axioms planar_second_tendsto_critical
#print axioms sqrt_deficit_momentTwo
end WP.V5.DenseM2
