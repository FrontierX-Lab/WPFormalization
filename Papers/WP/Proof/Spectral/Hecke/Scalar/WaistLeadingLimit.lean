import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics
/-! Actual scalar leading limits follow from the quantitative remainder;
they contain no model-energy or spectral identification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma actual_deficit_leading_limit :
    Tendsto (fun w:ℝ => w^2*heckeDeficit w) atTop (𝓝 1) := by
  obtain ⟨D,W,hD,hW,hTail⟩ := actual_deficit_tail_estimate
  have hB : ∀ᶠ w:ℝ in atTop,‖w^2*heckeDeficit w-1‖ ≤ D*(log w/w) := by
    filter_upwards [eventually_ge_atTop W] with w hw
    have hwp : 0 < w := by linarith
    have hid : w^2*(heckeDeficit w-w⁻¹^2)=w^2*heckeDeficit w-1 := by field_simp
    rw [Real.norm_eq_abs,←hid,abs_mul,abs_of_nonneg (sq_nonneg w)]
    calc
      _ ≤ w^2*(D*log w/w^3) := mul_le_mul_of_nonneg_left (hTail w hw).1 (sq_nonneg w)
      _ = _ := by field_simp
  have hR : Tendsto (fun w:ℝ => D*(log w/w)) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul D
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hB hR

lemma waist_exponential_ratio (s:ℝ) :
    exp (s/2)/(2*cosh (s/4))^2=(1+exp (-s/2))⁻¹^2 := by
  have hE2 : exp (s/2)=exp (s/4)^2 := by
    rw [←exp_nat_mul]
    congr 1
    ring
  have hEm2 : exp (-s/2)=(exp (s/4))⁻¹^2 := by
    rw [show -s/2= -(s/2) by ring,exp_neg,hE2,inv_pow]
  rw [cosh_eq,exp_neg,hE2,hEm2]
  field_simp [exp_ne_zero]

lemma actual_waist_leading_limit :
    Tendsto (fun s:ℝ => waistProfile s*exp (s/2)) atTop (𝓝 1) := by
  have hQ := actual_deficit_leading_limit.comp waist_coordinate_tendsto_atTop
  have hE : Tendsto (fun s:ℝ => exp (-s/2)) atTop (𝓝 0) := by
    convert tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)) using 1
    funext s
    simp only [Function.comp_apply,id_eq]
    congr 1
    ring
  have hRatio : Tendsto (fun s:ℝ => (1+exp (-s/2))⁻¹^2) atTop (𝓝 1) := by
    simpa only [add_zero,inv_one,one_pow] using ((tendsto_const_nhds.add hE).inv₀ (by norm_num : (1:ℝ)+0≠0)).pow 2
  convert hQ.mul hRatio using 1
  · funext s
    rw [←waist_exponential_ratio]
    unfold waistProfile
    dsimp only [Function.comp_apply]
    have hW : 2*cosh (s/4)≠0 := ne_of_gt (by positivity)
    field_simp
  · norm_num

end WP.V5.Spectral.HeckeScalarProof
