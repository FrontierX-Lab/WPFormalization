import Papers.WP.Proof.Geometry.CuspOpeningWedge
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

/-! The actual axis of the real Möbius generator in (O.3). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

/-- The actual determinant-one generator of the opened leaf. -/
def openingMatrix (d : ℝ) : SL(2, ℝ) :=
  ⟨!![1+d, 1; d, 1], by simp [Matrix.det_fin_two]⟩

theorem openingMatrix_smul_coe (d : ℝ) (z : ℍ) :
    ((openingMatrix d • z : ℍ) : ℂ) = openingMobius d z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [openingMatrix,openingMobius]

theorem openingMatrix_trace (d : ℝ) : Matrix.trace (openingMatrix d).val = 2 + d := by
  simp [openingMatrix,Matrix.trace_fin_two]
  ring

theorem openingMatrix_hyperbolic {d : ℝ} (hd : 0 < d) :
    2 < |Matrix.trace (openingMatrix d).val| := by
  rw [openingMatrix_trace,abs_of_pos (by positivity)]
  linarith

/-- The radius of the semicircle on which the actual generator attains its
minimum Poincaré displacement. -/
def openingAxisRadius (d : ℝ) : ℝ := Real.sqrt (1/4+1/d)

theorem openingAxisRadius_pos {d : ℝ} (hd : 0 < d) : 0 < openingAxisRadius d := by
  unfold openingAxisRadius
  positivity

theorem openingAxisRadius_sq {d : ℝ} (hd : 0 < d) :
    openingAxisRadius d ^ 2 = 1/4+1/d := by
  unfold openingAxisRadius
  exact Real.sq_sqrt (by positivity)

private def openingDenominator (d : ℝ) (z : ℍ) : ℂ := (d : ℂ) * (z : ℂ) + 1

private theorem openingDenominator_ne_zero {d : ℝ} (hd : 0 < d) (z : ℍ) :
    openingDenominator d z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [openingDenominator,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_im,Complex.zero_im,zero_mul,add_zero,
    UpperHalfPlane.coe_im] at hi
  exact (mul_ne_zero hd.ne' z.im_ne_zero) hi

private theorem openingMatrix_im (d : ℝ) (z : ℍ) :
    (openingMatrix d • z).im = z.im / Complex.normSq (openingDenominator d z) := by
  rw [← UpperHalfPlane.coe_im,openingMatrix_smul_coe]
  unfold openingMobius openingDenominator
  rw [Complex.div_im]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,Complex.one_im,zero_mul,add_zero,
    Complex.add_re,Complex.mul_re,sub_zero,Complex.one_re]
  ring

private theorem opening_difference {d : ℝ} (hd : 0 < d) (z : ℍ) :
    (z : ℂ) - ((openingMatrix d • z : ℍ) : ℂ) =
      ((d:ℂ) * (z:ℂ)^2 - (d:ℂ) * (z:ℂ) - 1) / openingDenominator d z := by
  rw [openingMatrix_smul_coe]
  unfold openingMobius
  change (z:ℂ) - (((1+d:ℝ):ℂ)*(z:ℂ)+1) / openingDenominator d z = _
  field_simp [openingDenominator_ne_zero hd z]
  unfold openingDenominator
  push_cast
  ring

private theorem opening_displacement_square (d : ℝ) (z : ℍ) :
    Complex.normSq ((d:ℂ) * (z:ℂ)^2 - (d:ℂ) * (z:ℂ) - 1) =
      (d*(z.re^2+z.im^2-z.re)-1)^2 + (d^2+4*d)*z.im^2 := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_two,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,
    Complex.one_re,Complex.one_im,zero_mul,add_zero,sub_zero]
  ring

/-- The excess of the actual displacement over its axial value is one
nonnegative square, evaluated on the original upper half-plane. -/
theorem openingMatrix_cosh_displacement {d : ℝ} (hd : 0 < d) (z : ℍ) :
    Real.cosh (dist z (openingMatrix d • z)) =
      1 + (d^2+4*d)/2 + (d*(z.re^2+z.im^2-z.re)-1)^2/(2*z.im^2) := by
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,Complex.sq_norm,
    opening_difference hd z,openingMatrix_im,Complex.normSq_div,opening_displacement_square]
  field_simp [z.im_ne_zero,
    (Complex.normSq_pos.mpr (openingDenominator_ne_zero hd z)).ne']
  ring

/-- This is the actual isometric axis constructed for the determinant-one
matrix, characterized as the original Euclidean semicircle. -/
theorem openingMatrix_axis_iff {d : ℝ} (hd : 0 < d) (z : ℍ) :
    z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ↔
      (z.re-1/2)^2 + z.im^2 = openingAxisRadius d ^ 2 := by
  have hA := openingMatrix_hyperbolic hd
  let t := translationLength (openingMatrix d)
  have ht : 0 < t := translationLength_pos (openingMatrix d) hA
  have htrace := abs_trace_eq_cosh_translationLength (openingMatrix d) hA
  rw [openingMatrix_trace,abs_of_pos (by positivity)] at htrace
  change 2+d = 2*Real.cosh (t/2) at htrace
  have hcosh : Real.cosh t = 1 + (d^2+4*d)/2 := by
    rw [show t = 2*(t/2) by ring,Real.cosh_two_mul]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (t/2),congrArg (fun x : ℝ => x^2) htrace]
  rw [← hyperbolic_minimum_iff (openingMatrix d) hA,openingAxisRadius_sq hd]
  change dist z (openingMatrix d • z) = t ↔ _
  have hcoshEq : Real.cosh (dist z (openingMatrix d • z)) = Real.cosh t ↔
      dist z (openingMatrix d • z) = t := by
    constructor
    · intro h
      exact le_antisymm
        (by simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (openingMatrix d • z)),
          abs_of_pos ht] using Real.cosh_le_cosh.mp h.le)
        (by simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (openingMatrix d • z)),
          abs_of_pos ht] using Real.cosh_le_cosh.mp h.ge)
    · exact congrArg Real.cosh
  rw [← hcoshEq,hcosh,openingMatrix_cosh_displacement hd z]
  have hDen : 0 < 2*z.im^2 := by positivity
  constructor
  · intro h
    have hzero : (d*(z.re^2+z.im^2-z.re)-1)^2 / (2*z.im^2) = 0 := by linarith only [h]
    have hn := (div_eq_zero_iff.mp hzero).resolve_right hDen.ne'
    have hn₀ := sq_eq_zero_iff.mp hn
    have he : z.re^2 + z.im^2-z.re = 1/d := (eq_div_iff hd.ne').2 (by nlinarith only [hn₀])
    nlinarith only [he]
  · intro h
    have he : z.re^2 + z.im^2-z.re = 1/d := by nlinarith only [h]
    have hn : d*(z.re^2 + z.im^2-z.re)-1 = 0 := by
      rw [he]
      field_simp [hd.ne']
      ring
    rw [hn]
    simp

end WP.V5.CuspOpening
