import Papers.WP.Proof.Spectral.RegularizedHeatSource.CriticalFourierSeam

/-! The exact oscillatory critical cusp boundary grows at most
logarithmically in the physical height, uniformly on the real line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

/-- A bounded threshold slope gives the uniform original seam bound. -/
theorem critical_fourier_seam_abs_le
    (b : ℝ→ℂ) (M B : ℝ) (hM : 0≤M) (hB : ‖b 0‖≤B)
    (hSlope : ∀ r,‖(r⁻¹:ℝ) • (b r-b 0)‖≤M) (hZero : (b 0).im=0)
    (L r : ℝ) : |criticalFourierSeam b L r|≤M+B*|L| := by
  have hB₀ : 0≤B := (norm_nonneg _).trans hB
  by_cases hr : r=0
  · subst r
    unfold criticalFourierSeam
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,div_zero,Complex.zero_re,abs_zero]
    positivity
  let g := (r⁻¹:ℝ) • (b r-b 0)
  let e := Complex.exp ((L*r:ℝ)*Complex.I)
  let Z := conj (b r)*e
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr
  have hC : conj e=Complex.exp (-(L*r:ℝ)*Complex.I) := by
    simp only [e,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]
  have hZ : Z-conj Z=((2*Z.im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have hRead : criticalFourierSeam b L r=Z.im/r := by
    unfold criticalFourierSeam
    rw [←hC]
    have he : conj (b r)*e-b r*conj e=Z-conj Z := by
      simp [Z]
    rw [he,hZ]
    rw [show ((2*Z.im:ℝ):ℂ)*Complex.I/(2*(r:ℂ)*Complex.I)=((Z.im/r:ℝ):ℂ) by
      push_cast
      field_simp [hrC,Complex.I_ne_zero],Complex.ofReal_re]
  have hb0 : conj (b 0)=((b 0).re:ℂ) := by
    apply Complex.ext <;> simp [hZero]
  have hBr : b r=b 0+(r:ℂ)*g := by
    dsimp [g]
    rw [Complex.ofReal_inv]
    field_simp [hrC] <;> ring
  have hZI : Z.im=(b 0).re * Real.sin (L*r)+r*(conj g*e).im := by
    dsimp only [Z]
    rw [hBr]
    simp only [map_add,map_mul,hb0,Complex.conj_ofReal,add_mul,mul_assoc,Complex.add_im,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    rw [show e.im=Real.sin (L*r) from Complex.exp_ofReal_mul_I_im (L*r)]
  have hNormE : ‖e‖=1 := by simp [e,Complex.norm_exp,Complex.mul_re]
  have hSin : |Real.sin (L*r)/r|≤|L| := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hr)).mpr (Real.abs_sin_le_abs.trans_eq (abs_mul _ _))
  have hCoef : |(b 0).re|≤B := (Complex.abs_re_le_norm _).trans hB
  have hRem : |(conj g*e).im|≤M := by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_conj,hNormE,mul_one]
    exact hSlope r
  rw [hRead,hZI]
  have hEq : ((b 0).re * Real.sin (L*r)+r*(conj g*e).im)/r =
      (b 0).re*(Real.sin (L*r)/r)+(conj g*e).im := by field_simp [hr]
  rw [hEq]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,add_comm M]
    exact add_le_add (mul_le_mul hCoef hSin (abs_nonneg _) hB₀) hRem)

/-- Away from the threshold, the unchanged oscillatory quotient is
bounded by the trace divided by the actual critical frequency. -/
theorem critical_fourier_seam_abs_le_norm_div (b : ℝ→ℂ) (L r : ℝ) (hr : r≠0) :
    |criticalFourierSeam b L r|≤‖b r‖/|r| := by
  let e₁ := Complex.exp ((L*r:ℝ)*Complex.I)
  let e₂ := Complex.exp (-(L*r:ℝ)*Complex.I)
  have h₁ : ‖e₁‖=1 := by simp [e₁,Complex.norm_exp,Complex.mul_re]
  have h₂ : ‖e₂‖=1 := by simp [e₂,Complex.norm_exp,Complex.mul_re]
  unfold criticalFourierSeam
  change |((conj (b r)*e₁-b r*e₂)/(2*(r:ℂ)*Complex.I)).re|≤_
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div]
  have hN : ‖(2:ℂ)*(r:ℂ)*Complex.I‖=2*|r| := by
    simp [Real.norm_eq_abs]
  rw [hN]
  have hnum : ‖conj (b r)*e₁-b r*e₂‖≤2*‖b r‖ := by
    apply (norm_sub_le _ _).trans_eq
    rw [norm_mul,norm_mul,Complex.norm_conj,h₁,h₂,mul_one,two_mul]
  calc
    _ ≤ (2*‖b r‖)/(2*|r|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat
