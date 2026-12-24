import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayGrowth

/-! Uniform exponential control for all directions in a closed cone separated
from the real Borel singular directions. Constants do not depend on direction. -/
noncomputable section
namespace WP.Analysis.PainleveBorel

lemma slitBorelH_scaled_direction_bound {m : ℝ} (hm : 0 < m) {w : ℂ}
    (hwnorm : ‖w‖≤1) (hwim : m ≤ |w.im|) (R : ℝ) (hR : 0≤R) :
    ‖slitBorelH ((R:ℂ)*w)‖≤(1/8:ℝ)*Real.exp ((8/m+1)*R) := by
  have hw : w≠0 := by intro h; simp [h] at hwim; linarith
  let r : ℝ := ‖w‖
  have hr : 0<r := norm_pos_iff.mpr hw
  let v : ℂ := ((r⁻¹:ℝ):ℂ)*w
  have hvnorm : ‖v‖=1 := by
    dsimp [v]
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hvim : |v.im|=r⁻¹*|w.im| := by
    simp only [v, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hmvi : m ≤ |v.im| := by
    rw [hvim]
    apply hwim.trans
    exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hr).mpr hwnorm)
  have hvpos : 0 < |v.im| := hm.trans_le hmvi
  have hvi : v.im≠0 := abs_pos.mp hvpos
  have hva : |v.im|≤1 := by simpa only [hvnorm] using Complex.abs_im_le_norm v
  have hpoint : ((R*r:ℝ):ℂ)*v=(R:ℂ)*w := by
    dsimp [v]
    push_cast
    rw [mul_assoc, ← mul_assoc (r:ℂ), mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
  have hbound := slitBorelH_unitRay_exp_bound hvnorm hvi (R*r) (mul_nonneg hR hr.le)
  rw [hpoint] at hbound
  have hrho : rayVolterraRadius (2/|v.im|)=|v.im|/8 := by
    unfold rayVolterraRadius
    field_simp
    norm_num
  have hweight : rayVolterraWeight (2/|v.im|)≤8/m+1 := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8) hm hmvi
    unfold rayVolterraWeight
    convert add_le_add_right hh 1 using 1 <;> ring
  have hRr : R*r≤R := mul_le_of_le_one_right hR hwnorm
  have hexp : Real.exp (rayVolterraWeight (2/|v.im|)*(R*r))≤Real.exp ((8/m+1)*R) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hweight (mul_nonneg hR hr.le)).trans
      (mul_le_mul_of_nonneg_left hRr (by positivity))
  apply hbound.trans
  rw [hrho]
  exact mul_le_mul (by linarith : |v.im|/8≤(1/8:ℝ)) hexp (Real.exp_pos _).le (by norm_num)

end WP.Analysis.PainleveBorel
