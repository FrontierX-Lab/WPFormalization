import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereScaleDefinitions
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereCoefficientLimit
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Papers.WP.Proof.Coefficients.V5FixedGenusMarked.Elementary

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter WP.Analysis
open scoped Topology

lemma sphere_scale_pos (N : ℕ) : 0 < sphereLeadingScale N := by
  unfold sphereLeadingScale
  exact mul_pos (mul_pos (mul_pos (pow_pos (by unfold physicalP; positivity) _) (by positivity))
    (Real.rpow_pos_of_pos (by positivity) _)) (zpow_pos xCritical_pos_parameter _)


lemma planar_volume_coefficient (P : PsiTheory) (j : ℕ) :
    volumeModel P 0 (j+3) = physicalP^j*((j+1).factorial:ℝ)*
      realCoeff (PositiveConvolution.planarInverse P) (j+1) := by
  have h := WP.FixedGenus.derivative_coefficient_volume P 0 2 (j+1)
  have hd : dimension 0 (j+3)=j := by unfold dimension;omega
  rw [show j+1+2=j+3 by omega,hd] at h
  change realCoeff (PositiveConvolution.planarInverse P) (j+1)=_ at h
  rw [physicalP]
  exact ((eq_div_iff (by positivity)).mp h).symm.trans (by ring)

lemma planar_volume_ratio_identity (P : PsiTheory) (j : ℕ) :
    volumeModel P 0 (j+3) / sphereLeadingScale (j+3) =
      (realCoeff (PositiveConvolution.planarInverse P) (j+1) * xCritical^(j+1) /
        Real.rpow ((j:ℝ)+1) (-3/2:ℝ)) * xCritical^2 *
        Real.rpow (((j:ℝ)+1+3)/((j:ℝ)+1)) (7/2:ℝ) /
        ((((j:ℝ)+1+1)/((j:ℝ)+1))*(((j:ℝ)+1+2)/((j:ℝ)+1))) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hj4 : 0 < (j:ℝ)+1+3 := by positivity
  have hx : xCritical ≠ 0 := xCritical_pos_parameter.ne'
  have hp : physicalP ≠ 0 := by unfold physicalP;positivity
  have hr : Real.rpow ((j:ℝ)+1) (-3/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hj _).ne'
  have hr4 : Real.rpow ((j:ℝ)+1+3) (7/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hj4 _).ne'
  have hrpow : Real.rpow ((j:ℝ)+1) (7/2:ℝ) * Real.rpow ((j:ℝ)+1) (-3/2:ℝ) = ((j:ℝ)+1)^2 := by
    simp only [Real.rpow_eq_pow]
    rw [←Real.rpow_add hj]
    norm_num
  have hf : ((j+3).factorial:ℝ)=((j:ℝ)+3)*((j:ℝ)+2)*((j+1).factorial:ℝ) := by
    rw [show j+3=j+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  rw [planar_volume_coefficient,sphereLeadingScale,show j+3-3=j by omega,hf,
    ]
  simp only [Real.rpow_eq_pow] at hr hr4 hrpow ⊢
  rw [Real.div_rpow hj4.le hj.le]
  rw [zpow_neg,zpow_natCast]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  rw [show (-7/2:ℝ)=-(7/2:ℝ) by norm_num,Real.rpow_neg (by positivity),pow_add]
  have hj4eq : (j:ℝ)+3+1=(j:ℝ)+1+3 := by ring
  rw [hj4eq]
  field_simp [hx,hp,hr,hr4]
  simp only [neg_div] at hrpow ⊢
  linear_combination
    (realCoeff (PositiveConvolution.planarInverse P) (j+1) * xCritical^j*xCritical *
      ((j:ℝ)+2)*((j:ℝ)+3)) * hrpow


lemma planar_volume_ratio_limit (P : PsiTheory) :
    Tendsto (fun j : ℕ => volumeModel P 0 (j+3)/sphereLeadingScale (j+3)) atTop
      (𝓝 (Real.pi^2*WP.V5.Brownian.coefficientConstant*xCritical^2)) := by
  have hc := (planar_coefficient_limit P).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one] at hc
  have htop := WP.V5.Stage1.FixedGenusMarked.shifted_power_ratio_tendsto 3 (7/2:ℝ)
  have hden := (WP.V5.Stage1.FixedGenusMarked.shifted_index_ratio_tendsto 1).mul
    (WP.V5.Stage1.FixedGenusMarked.shifted_index_ratio_tendsto 2)
  have h := ((hc.mul_const (xCritical^2)).mul htop).div hden (by norm_num)
  simp only [mul_one,div_one] at h
  apply h.congr'
  filter_upwards with j
  simpa only [Pi.div_apply,Nat.cast_one,Nat.cast_ofNat] using (planar_volume_ratio_identity P j).symm

end WP.V5.DenseGeometry.SphereVolume
