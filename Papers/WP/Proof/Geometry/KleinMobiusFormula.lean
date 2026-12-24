import Papers.WP.Proof.Geometry.KleinHomeomorph
import Papers.WP.Proof.Geometry.FractionalAffineConvexity

noncomputable section
open scoped UpperHalfPlane
open Matrix Set

namespace WP.Geometry.HyperbolicGaussBonnet

def kleinActionDenom (g : GL (Fin 2) ℝ) (w : ℂ) : ℝ :=
  (g 0 0 ^ 2 + g 1 0 ^ 2) * (1 + w.im) +
    2 * (g 0 0 * g 0 1 + g 1 0 * g 1 1) * w.re +
    (g 0 1 ^ 2 + g 1 1 ^ 2) * (1 - w.im)

def kleinActionNumer (g : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  ⟨2 * g 0 0 * g 1 0 * (1 + w.im) +
      2 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) * w.re +
      2 * g 0 1 * g 1 1 * (1 - w.im),
    (g 0 0 ^ 2 - g 1 0 ^ 2) * (1 + w.im) +
      2 * (g 0 0 * g 0 1 - g 1 0 * g 1 1) * w.re +
      (g 0 1 ^ 2 - g 1 1 ^ 2) * (1 - w.im)⟩

def kleinAction (g : GL (Fin 2) ℝ) : ℂ → ℂ :=
  fractionalAffine (kleinActionNumer g) (kleinActionDenom g)

theorem normSq_mobius_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    Complex.normSq ((g • z : ℍ) : ℂ) =
      Complex.normSq (UpperHalfPlane.num g z) / Complex.normSq (UpperHalfPlane.denom g z) := by
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ]
  split_ifs <;> simp

def mobiusEnergy (g : GL (Fin 2) ℝ) (z : ℍ) : ℝ :=
  Complex.normSq (UpperHalfPlane.num g z) + Complex.normSq (UpperHalfPlane.denom g z)

theorem mobiusEnergy_pos (g : GL (Fin 2) ℝ) (z : ℍ) : 0 < mobiusEnergy g z :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (UpperHalfPlane.normSq_denom_pos g z.im_ne_zero)

theorem kleinDenom_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    kleinDenom (g • z) = mobiusEnergy g z / Complex.normSq (UpperHalfPlane.denom g z) := by
  have hq := UpperHalfPlane.normSq_denom_pos g z.im_ne_zero
  have hn := normSq_mobius_smul g z
  rw [Complex.normSq_apply] at hn
  dsimp only [kleinDenom, mobiusEnergy]
  rw [show (g • z).re ^ 2 + (g • z).im ^ 2 =
      Complex.normSq (UpperHalfPlane.num g z) / Complex.normSq (UpperHalfPlane.denom g z) by
    simpa only [pow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using hn]
  field_simp

theorem kleinActionDenom_klein (g : GL (Fin 2) ℝ) (z : ℍ) :
    kleinActionDenom g (klein z) = 2 * mobiusEnergy g z / kleinDenom z := by
  dsimp only [kleinActionDenom, klein, mobiusEnergy]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.normSq_apply,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
  dsimp only [kleinDenom]
  field_simp
  ring

theorem kleinActionDenom_pos (g : GL (Fin 2) ℝ) (w : ℂ) (hw : ‖w‖ < 1) :
    0 < kleinActionDenom g w := by
  let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hw⟩
  rw [← klein_inverseKlein w hw, kleinActionDenom_klein]
  exact div_pos (mul_pos (by norm_num) (mobiusEnergy_pos g z)) (kleinDenom_pos z)

theorem kleinActionNumer_klein (g : GL (Fin 2) ℝ) (z : ℍ) :
    kleinActionNumer g (klein z) =
      (2 * mobiusEnergy g z / kleinDenom z) • klein (g • z) := by
  have hq := UpperHalfPlane.normSq_denom_pos g z.im_ne_zero
  have hE := mobiusEnergy_pos g z
  have hD := kleinDenom_pos z
  have hre := UpperHalfPlane.re_smul g z
  rw [Complex.div_re] at hre
  have hn := normSq_mobius_smul g z
  rw [Complex.normSq_apply] at hn
  have hsum : (g • z).re ^ 2 + (g • z).im ^ 2 =
      Complex.normSq (UpperHalfPlane.num g z) / Complex.normSq (UpperHalfPlane.denom g z) := by
    simpa only [pow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using hn
  apply Complex.ext
  · simp only [kleinActionNumer, klein, Complex.smul_re, smul_eq_mul]
    rw [kleinDenom_smul, hre]
    field_simp
    dsimp only [mobiusEnergy, kleinDenom]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
    ring
  · simp only [kleinActionNumer, klein, Complex.smul_im, smul_eq_mul]
    rw [kleinDenom_smul, hsum]
    field_simp
    dsimp only [mobiusEnergy, kleinDenom]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.normSq_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
    ring

theorem kleinAction_klein (g : GL (Fin 2) ℝ) (z : ℍ) :
    kleinAction g (klein z) = klein (g • z) := by
  change (kleinActionDenom g (klein z))⁻¹ • kleinActionNumer g (klein z) = _
  rw [kleinActionNumer_klein, ← kleinActionDenom_klein, smul_smul,
    inv_mul_cancel₀ (kleinActionDenom_pos g _ (klein_norm_lt_one z)).ne', one_smul]

end WP.Geometry.HyperbolicGaussBonnet
