import Papers.WP.Proof.Geometry.HyperbolicClassification
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.Axial.Deformation

open Classification

/-- Explicit interpolation from an arbitrary upper-half-plane point to a
point of the imaginary axis, with logarithmic height. -/
def interpolate (r t L : ℝ) (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ⟨(1 - r) * z.re,
    Real.exp ((1 - r) * Real.log z.im + r * (t * L))⟩ (Real.exp_pos _)

theorem interpolate_zero (t L : ℝ) (z : ℍ) : interpolate 0 t L z = z := by
  apply UpperHalfPlane.ext_re_im
  · simp [interpolate]
  · simpa [interpolate] using Real.exp_log z.im_pos

theorem interpolate_one (t L : ℝ) (z : ℍ) : interpolate 1 t L z = axis (t * L) := by
  apply UpperHalfPlane.ext_re_im <;> simp [interpolate, axis]

/-- The diagonal deck endpoint condition is maintained during the explicit
deformation, not assumed as a new topological interface. -/
theorem interpolate_diagonal_endpoints (r L : ℝ) (z : ℍ) :
    interpolate r 1 L (diagonal L • z) = diagonal L • interpolate r 0 L z := by
  apply UpperHalfPlane.ext_re_im
  · change (1 - r) * (diagonal L • z).re = (diagonal L • interpolate r 0 L z).re
    simp only [diagonal_smul, UpperHalfPlane.pos_real_re]
    change (1 - r) * (Real.exp L * z.re) = Real.exp L * ((1 - r) * z.re)
    ring
  · change Real.exp ((1 - r) * Real.log (diagonal L • z).im + r * (1 * L)) =
      (diagonal L • interpolate r 0 L z).im
    rw [diagonal_smul_im, diagonal_smul_im,
      Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero, Real.log_exp]
    change Real.exp ((1 - r) * (L + Real.log z.im) + r * (1 * L)) =
      Real.exp L * Real.exp ((1 - r) * Real.log z.im + r * (0 * L))
    rw [← Real.exp_add]
    congr 1
    ring

theorem continuous_interpolate (F : C(unitInterval, ℍ)) (L : ℝ) :
    Continuous (fun p : unitInterval × unitInterval =>
      interpolate (p.1 : ℝ) (p.2 : ℝ) L (F p.2)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hreal : Continuous (fun p : unitInterval × unitInterval =>
      (1 - (p.1 : ℝ)) * (F p.2).re) := by fun_prop
  have himag : Continuous (fun p : unitInterval × unitInterval =>
      Real.exp ((1 - (p.1 : ℝ)) * Real.log (F p.2).im + (p.1 : ℝ) * ((p.2 : ℝ) * L))) := by
    have hlog : Continuous (fun p : unitInterval × unitInterval => Real.log (F p.2).im) :=
      (UpperHalfPlane.continuous_im.comp (F.continuous.comp continuous_snd)).log
        (fun p => (F p.2).im_ne_zero)
    exact Real.continuous_exp.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hlog).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const)))
  convert (Complex.continuous_ofReal.comp hreal).add
    ((Complex.continuous_ofReal.comp himag).mul (continuous_const : Continuous (fun _ => Complex.I))) using 1
  funext p
  apply Complex.ext <;>
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, interpolate,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, sub_zero]

/-- The proved normal form conjugates the actual action, including negative
trace matrices whose central sign is ineffective. -/
theorem action_via_conjugator (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    A • (conjugator A hA • z) = conjugator A hA • (diagonal (traceLength A) • z) := by
  rcases conjugator_spec A hA with h | h
  · calc
      A • (conjugator A hA • z) =
          (conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹) •
            (conjugator A hA • z) := congrArg (· • (conjugator A hA • z)) h
      _ = _ := by rw [mul_smul, mul_smul, inv_smul_smul]
  · calc
      A • (conjugator A hA • z) =
          (-(conjugator A hA * diagonal (traceLength A) * (conjugator A hA)⁻¹)) •
            (conjugator A hA • z) := congrArg (· • (conjugator A hA • z)) h
      _ = _ := by rw [neg_smul, mul_smul, mul_smul, inv_smul_smul]

/-- A concrete continuous deformation of any actual lifted curve with
hyperbolic deck endpoint to the classified hyperbolic axis traversal. -/
def axisDeformation (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (F : C(unitInterval, ℍ)) : C(unitInterval × unitInterval, ℍ) :=
  let E : C(unitInterval, ℍ) :=
    ⟨fun t => (conjugator A hA)⁻¹ • F t,
      (isometry_smul ℍ ((conjugator A hA)⁻¹)).continuous.comp F.continuous⟩
  ⟨fun p => conjugator A hA • interpolate (p.1 : ℝ) (p.2 : ℝ) (traceLength A) (E p.2),
    (isometry_smul ℍ (conjugator A hA)).continuous.comp (continuous_interpolate E _)⟩

theorem axisDeformation_zero (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (F : C(unitInterval, ℍ)) (t : unitInterval) : axisDeformation A hA F (0, t) = F t := by
  change conjugator A hA • interpolate 0 (t : ℝ) (traceLength A)
    ((conjugator A hA)⁻¹ • F t) = _
  rw [interpolate_zero, smul_inv_smul]

theorem axisDeformation_one (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (F : C(unitInterval, ℍ)) (t : unitInterval) :
    axisDeformation A hA F (1, t) = hyperbolicAxis A hA ((t : ℝ) * translationLength A) := by
  change conjugator A hA • interpolate 1 (t : ℝ) (traceLength A)
    ((conjugator A hA)⁻¹ • F t) = _
  rw [interpolate_one, translationLength_eq_traceLength A hA]
  rfl

theorem axisDeformation_endpoints (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (F : C(unitInterval, ℍ)) (hF : F 1 = A • F 0) (r : unitInterval) :
    axisDeformation A hA F (r, 1) = A • axisDeformation A hA F (r, 0) := by
  have he : (conjugator A hA)⁻¹ • F 1 =
      diagonal (traceLength A) • ((conjugator A hA)⁻¹ • F 0) := by
    apply (isometry_smul ℍ (conjugator A hA)).injective
    dsimp only
    rw [smul_inv_smul, ← action_via_conjugator, smul_inv_smul, hF]
  change conjugator A hA • interpolate (r : ℝ) 1 (traceLength A)
      ((conjugator A hA)⁻¹ • F 1) =
    A • (conjugator A hA • interpolate (r : ℝ) 0 (traceLength A)
      ((conjugator A hA)⁻¹ • F 0))
  rw [he, interpolate_diagonal_endpoints, action_via_conjugator]

end WP.Geometry.HyperbolicModel.Axial.Deformation
