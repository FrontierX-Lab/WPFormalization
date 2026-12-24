import Mathlib

/-! Negative normalized powers retain the same lower-radius constant c. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius

lemma rpow_of_sqrt_lower (c M R t : ℝ) (hc : 0 < c) (hM : 0 < M)
    (_hR : 0 < R) (hl : c*Real.sqrt M ≤ R) (ht : t ≤ 0) :
    Real.rpow R t ≤ Real.rpow c t*Real.rpow M (t/2) := by
  have he := Real.rpow_le_rpow_of_nonpos (mul_pos hc (Real.sqrt_pos.mpr hM)) hl ht
  have hp : (c*Real.sqrt M)^t=c^t*M^(t/2) := by
    rw [Real.mul_rpow hc.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      ←Real.rpow_mul hM.le]
    congr 1
    ring
  simpa only [Real.rpow_eq_pow] using he.trans_eq hp

lemma phase_radius_power_bound (c M R : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hR : 0 < R) (hl : c*Real.sqrt M ≤ R) (m : ℕ) (hm : 3 ≤ m) :
    Real.rpow R (2-(m:ℝ)) ≤ Real.rpow c (2-(m:ℝ))*Real.rpow M (1-(m:ℝ)/2) := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have he := rpow_of_sqrt_lower c M R (2-(m:ℝ)) hc hM hR hl (by linarith only [hm'])
  convert! he using 1
  ring

lemma amplitude_radius_power_bound (c M R : ℝ) (hc : 0 < c) (hM : 0 < M)
    (hR : 0 < R) (hl : c*Real.sqrt M ≤ R) (m : ℕ) :
    1/R^m ≤ 1/c^m*Real.rpow M (-(m:ℝ)/2) := by
  have he := rpow_of_sqrt_lower c M R (-(m:ℝ)) hc hM hR hl (neg_nonpos.mpr (Nat.cast_nonneg m))
  simpa only [Real.rpow_eq_pow,Real.rpow_neg hR.le,Real.rpow_neg hc.le,
    Real.rpow_natCast,one_div] using he

lemma normalized_phase_scaling_identity (a x h σ ρ : ℝ) (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (m : ℕ) :
    h*(a*x/ρ^m)/σ^m=a*(h*x/(σ*ρ)^2)*((σ*ρ)^2/(σ*ρ)^m) := by
  rw [mul_pow]
  field_simp [hσ,hρ]
  ring

end WP.V5.Stage1.NormalizedRadius
