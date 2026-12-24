import Papers.WP.Proof.Spectral.Hecke.Scalar.DeficitTailEstimate
/-! The same literal waist profile is a positive continuous strictly
decreasing scalar function, independent of any model Laplacian. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

def waistProfile (s:ℝ) : ℝ := heckeDeficit (2*cosh (s/4))

lemma waist_coordinate_ge_two (s:ℝ) : 2 ≤ 2*cosh (s/4) := by nlinarith [one_le_cosh (s/4)]

lemma waistProfile_continuousOn : ContinuousOn waistProfile (Ici (0:ℝ)) := by
  apply heckeDeficit_continuousOn.comp
    ((continuous_const.mul (continuous_cosh.comp (continuous_id.div_const 4))).continuousOn)
  intro s _
  exact waist_coordinate_ge_two s

lemma waistProfile_strictAntiOn : StrictAntiOn waistProfile (Ici (0:ℝ)) := by
  intro s hs t ht hst
  have hC : cosh (s/4) < cosh (t/4) := cosh_strictMonoOn
    (by change 0 ≤ s/4;exact div_nonneg hs (by norm_num)) (by change 0 ≤ t/4;exact div_nonneg ht (by norm_num)) (by linarith)
  exact heckeDeficit_strictAntiOn (waist_coordinate_ge_two s) (waist_coordinate_ge_two t) (by linarith)

lemma waistProfile_at_zero : waistProfile 0=1/4 := by
  unfold waistProfile
  norm_num only [zero_div,cosh_zero,mul_one]
  exact heckeDeficit_at_two

lemma waistProfile_positive (s:ℝ) : 0 < waistProfile s :=
  (heckeDeficit_bounds_closed _ (waist_coordinate_ge_two s)).1

lemma waist_coordinate_tendsto_atTop : Tendsto (fun s:ℝ => 2*cosh (s/4)) atTop atTop := by
  have he := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))
  apply tendsto_atTop_mono (fun s => ?_) he
  change exp (s/4) ≤ 2*cosh (s/4)
  rw [cosh_eq]
  nlinarith [exp_pos (-(s/4))]

lemma waistProfile_tendsto_zero : Tendsto waistProfile atTop (𝓝 0) :=
  heckeDeficit_tendsto_zero.comp waist_coordinate_tendsto_atTop

end WP.V5.Spectral.HeckeScalarProof
