import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

open Classification

/-- Logarithmic height and horizontal slope give actual global coordinates
on the upper half plane in which positive dilations are vertical translations. -/
def planeCoordinates : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (z.re / z.im, Real.log z.im)
  invFun p := ⟨⟨p.1 * Real.exp p.2, Real.exp p.2⟩, Real.exp_pos _⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [Real.exp_log z.im_pos, z.im_ne_zero]
  right_inv p := by
    simp [Real.exp_ne_zero]
  continuous_toFun :=
    (UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im
      (fun z => z.im_ne_zero)).prodMk
      (UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero))
  continuous_invFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have hr : Continuous (fun p : ℝ × ℝ => p.1 * Real.exp p.2) := by fun_prop
    have hi : Continuous (fun p : ℝ × ℝ => Real.exp p.2) := by fun_prop
    convert (Complex.continuous_ofReal.comp hr).add
      ((Complex.continuous_ofReal.comp hi).mul
        (continuous_const : Continuous (fun _ => Complex.I))) using 1
    funext p
    apply Complex.ext <;>
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero]

theorem planeCoordinates_diagonal (L : ℝ) (z : ℍ) :
    planeCoordinates (diagonal L • z) =
      ((planeCoordinates z).1, (planeCoordinates z).2 + L) := by
  apply Prod.ext
  · change (diagonal L • z).re / (diagonal L • z).im = z.re / z.im
    rw [diagonal_smul, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero L)
  · change Real.log (diagonal L • z).im = Real.log z.im + L
    rw [diagonal_smul_im, Real.log_mul (Real.exp_ne_zero L) z.im_ne_zero,
      Real.log_exp, add_comm]

/-- Coordinates for an arbitrary actual hyperbolic SL representative, including
negative trace: the already proved actual conjugator removes its central sign. -/
def coordinates (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) : ℍ ≃ₜ ℝ × ℝ :=
  (Homeomorph.smul (conjugator A hA)⁻¹).trans planeCoordinates

theorem coordinates_smul (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    coordinates A hA (A • z) =
      ((coordinates A hA z).1, (coordinates A hA z).2 + translationLength A) := by
  have he : (conjugator A hA)⁻¹ • (A • z) =
      diagonal (traceLength A) • ((conjugator A hA)⁻¹ • z) := by
    apply (isometry_smul ℍ (conjugator A hA)).injective
    dsimp only
    rw [smul_inv_smul, ← Deformation.action_via_conjugator, smul_inv_smul]
  change planeCoordinates ((conjugator A hA)⁻¹ • (A • z)) = _
  rw [he, planeCoordinates_diagonal, translationLength_eq_traceLength A hA]
  rfl

/-- Signed powers act by exactly their signed integer multiple of the actual
translation length, on every point, not only on the invariant axis. -/
theorem coordinates_zpow (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (n : ℤ) (z : ℍ) :
    coordinates A hA (A ^ n • z) =
      ((coordinates A hA z).1, (coordinates A hA z).2 + n * translationLength A) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_smul, coordinates_smul, ih]
    apply Prod.ext
    · rfl
    · simp only [Int.cast_add, Int.cast_one]
      ring
  | pred n ih =>
    have he := coordinates_smul A hA (A ^ (-(n : ℤ) - 1) • z)
    rw [← mul_smul, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, ih] at he
    apply Prod.ext
    · exact (congrArg Prod.fst he).symm
    · have hy := congrArg Prod.snd he
      simp only [Int.cast_neg, Int.cast_natCast] at hy
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      linarith

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
