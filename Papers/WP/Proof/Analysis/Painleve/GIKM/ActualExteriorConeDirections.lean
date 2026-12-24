import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorAdditiveJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse

/-! The original outgoing exterior arms, after their literal cyclic
rotations, lie asymptotically in the interior normalization cone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveKapaevActual
open scoped Topology

private theorem upperExteriorDirection_eq :
    (⟨-1,Real.sqrt 3⟩ : ℂ) = 2 * Complex.exp (I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
  have hθ : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,hθ,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring

private theorem lowerExteriorDirection_eq :
    (⟨-1,-Real.sqrt 3⟩ : ℂ) = 2 * Complex.exp (I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) := by
  have hθ : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,hθ,
      Real.cos_neg,Real.sin_neg,Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring

private theorem rotate_exteriorDirection (j : ℤ) (φ : ℝ) :
    kapaevRotation j ^ 3 * (2 * Complex.exp (I * (φ : ℂ))) =
      2 * Complex.exp (I * ((φ - 12 * Real.pi * j / 5 : ℝ) : ℂ)) := by
  rw [kapaevRotation,←Complex.exp_nat_mul,mul_left_comm,←Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem rotate_upperExteriorDirection :
    kapaevRotation 1 ^ 3 * (⟨-1,Real.sqrt 3⟩ : ℂ) =
      2 * Complex.exp (I * ((4 * Real.pi / 15 : ℝ) : ℂ)) := by
  rw [upperExteriorDirection_eq, rotate_exteriorDirection]
  norm_num only [Int.cast_one,mul_one]
  rw [show (2 * Real.pi / 3 - 12 * Real.pi / 5 : ℝ) = 4 * Real.pi / 15 - 2*Real.pi by ring,
    Complex.ofReal_sub,mul_sub,Complex.exp_sub]
  rw [show I * (((2 * Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ)*I by push_cast; ring,
    Complex.exp_two_pi_mul_I,div_one]

private theorem rotate_lowerExteriorDirection :
    kapaevRotation (-2) ^ 3 * (⟨-1,-Real.sqrt 3⟩ : ℂ) =
      2 * Complex.exp (I * ((2 * Real.pi / 15 : ℝ) : ℂ)) := by
  rw [lowerExteriorDirection_eq,rotate_exteriorDirection]
  norm_num only [Int.cast_neg, Int.cast_ofNat]
  rw [show (-(2 * Real.pi / 3) - 12 * Real.pi * (-2) / 5 : ℝ) =
      2 * Real.pi / 15 + 2*(2*Real.pi) by ring,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [show I * (((2*(2*Real.pi) : ℝ) : ℂ)) = 2 * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  rw [show 2*(2 * (Real.pi : ℂ)*I) = (2 * (Real.pi : ℂ)*I) + (2 * (Real.pi : ℂ)*I) by ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,mul_one]

private theorem tendsto_arg_affine_interior (B : ℂ) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) :
    Tendsto (fun t : ℝ => Complex.arg (B + (t : ℂ) * (2 * Complex.exp (I*(φ : ℂ)))))
      atTop (𝓝 φ) := by
  let U : ℂ := 2 * Complex.exp (I*(φ : ℂ))
  have hU : 0 < U.re := by
    dsimp only [U]
    rw [Complex.mul_re,Complex.exp_re]
    norm_num [Complex.mul_im]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hφ'⟩
  have hArg : Complex.arg U = φ := by
    dsimp only [U]
    rw [mul_comm I,Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (r := 2) (by norm_num) ⟨by linarith [Real.pi_pos],by linarith⟩
  have hI : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hV : Tendsto (fun t : ℝ => B * (t : ℂ)⁻¹ + U) atTop (𝓝 U) := by
    simpa only [mul_zero,zero_add] using (hI.const_mul B).add_const U
  have h := (Complex.continuousAt_arg (Or.inl hU)).tendsto.comp hV
  rw [hArg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change Complex.arg (B * (t : ℂ)⁻¹ + U) = Complex.arg (B + (t : ℂ)*U)
  rw [show B*(t : ℂ)⁻¹+U = (B+(t : ℂ)*U)*((t : ℂ)⁻¹) by
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']]
  rw [←Complex.ofReal_inv,Complex.arg_mul_real (inv_pos.mpr ht)]

/-- The actual upper ray enters the original positive angular cone of member −1
with limiting angle 4π/15 after the fixed spectral rotation. -/
theorem tendsto_original_upperExterior_rotated_arg (a : ℝ) :
    Tendsto (fun t : ℝ => Complex.arg (kapaevRotation 1 ^ 3 * kapaevPhysicalUpperRay a t))
      atTop (𝓝 (4 * Real.pi / 15)) := by
  have h := tendsto_arg_affine_interior (kapaevRotation 1 ^ 3 * (-2*(a : ℂ)))
    (φ := 4 * Real.pi / 15) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine h.congr' (Eventually.of_forall fun t => congrArg Complex.arg ?_)
  rw [←rotate_upperExteriorDirection]
  have hP : kapaevPhysicalUpperRay a t = -2*(a : ℂ) + (t : ℂ)*(⟨-1,Real.sqrt 3⟩ : ℂ) := by
    apply Complex.ext <;> simp [kapaevPhysicalUpperRay,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hP]
  ring

/-- The actual lower ray enters the original positive angular cone of member 2
with limiting angle 2π/15 after the fixed spectral rotation. -/
theorem tendsto_original_lowerExterior_rotated_arg (a : ℝ) :
    Tendsto (fun t : ℝ => Complex.arg (kapaevRotation (-2) ^ 3 * kapaevPhysicalLowerRay a t))
      atTop (𝓝 (2 * Real.pi / 15)) := by
  have h := tendsto_arg_affine_interior (kapaevRotation (-2) ^ 3 * (-2*(a : ℂ)))
    (φ := 2 * Real.pi / 15) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine h.congr' (Eventually.of_forall fun t => congrArg Complex.arg ?_)
  rw [←rotate_lowerExteriorDirection]
  have hP : kapaevPhysicalLowerRay a t = -2*(a : ℂ) + (t : ℂ)*(⟨-1,-Real.sqrt 3⟩ : ℂ) := by
    apply Complex.ext <;> simp [kapaevPhysicalLowerRay,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  rw [hP]
  ring

#print axioms tendsto_original_upperExterior_rotated_arg
#print axioms tendsto_original_lowerExterior_rotated_arg

end WP.Analysis.PainleveKapaevSaddleActual
