import Papers.WP.Proof.Geometry.SemiIdealGeodesics
import Mathlib.Analysis.Complex.Arg

noncomputable section
open scoped UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Center and radius of the genuine boundary-orthogonal circle through 0 and p. -/
def zeroInfinityRadius (p : ℍ) : ℝ := (p.re ^ 2 + p.im ^ 2) / (2 * p.re)

/-- The actual polar parameter of p on that circle, independent of area definitions. -/
def zeroInfinityAngle (p : ℍ) : ℝ := ((p : ℂ) - (zeroInfinityRadius p : ℂ)).arg

theorem zeroInfinityRadius_pos (p : ℍ) (hp : 0 < p.re) : 0 < zeroInfinityRadius p := by
  unfold zeroInfinityRadius
  exact div_pos (by nlinarith [sq_nonneg p.re, p.im_pos]) (by positivity)

theorem zeroInfinityRadius_identity (p : ℍ) (hp : 0 < p.re) :
    2 * zeroInfinityRadius p * p.re = p.re ^ 2 + p.im ^ 2 := by
  unfold zeroInfinityRadius
  field_simp

theorem zeroInfinity_circle_identity (p : ℍ) (hp : 0 < p.re) :
    (p.re - zeroInfinityRadius p) ^ 2 + p.im ^ 2 = zeroInfinityRadius p ^ 2 := by
  nlinarith [zeroInfinityRadius_identity p hp]

theorem norm_zeroInfinity_radius_vector (p : ℍ) (hp : 0 < p.re) :
    ‖(p : ℂ) - (zeroInfinityRadius p : ℂ)‖ = zeroInfinityRadius p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (zeroInfinityRadius_pos p hp).le).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_zero, sq] using
      zeroInfinity_circle_identity p hp

theorem zeroInfinity_radius_vector_ne_zero (p : ℍ) :
    (p : ℂ) - (zeroInfinityRadius p : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero,
    Complex.zero_im] at hi
  exact p.im_pos.ne' hi

theorem sin_zeroInfinityAngle (p : ℍ) (hp : 0 < p.re) :
    Real.sin (zeroInfinityAngle p) = p.im / zeroInfinityRadius p := by
  rw [zeroInfinityAngle, Complex.sin_arg, norm_zeroInfinity_radius_vector p hp]
  simp only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero]

theorem cos_zeroInfinityAngle (p : ℍ) (hp : 0 < p.re) :
    Real.cos (zeroInfinityAngle p) = (p.re - zeroInfinityRadius p) / zeroInfinityRadius p := by
  rw [zeroInfinityAngle, Complex.cos_arg (zeroInfinity_radius_vector_ne_zero p),
    norm_zeroInfinity_radius_vector p hp]
  rfl

theorem zeroInfinityAngle_mem (p : ℍ) (hp : 0 < p.re) :
    zeroInfinityAngle p ∈ Ioo 0 Real.pi := by
  have hnonneg : 0 ≤ zeroInfinityAngle p := Complex.arg_nonneg_iff.mpr (by
    simpa only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero]
      using p.im_pos.le)
  have hne : zeroInfinityAngle p ≠ 0 := by
    intro he
    have h := sin_zeroInfinityAngle p hp
    rw [he, Real.sin_zero] at h
    exact (ne_of_gt (div_pos p.im_pos (zeroInfinityRadius_pos p hp))) h.symm
  refine ⟨lt_of_le_of_ne hnonneg hne.symm, ?_⟩
  exact Complex.arg_lt_pi_iff.mpr (Or.inr (by
    simpa only [Complex.sub_im, UpperHalfPlane.coe_im, Complex.ofReal_im, sub_zero]
      using p.im_pos.ne'))

theorem circleCurve_zeroInfinity_finite_vertex (p : ℍ) (hp : 0 < p.re) :
    circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p) (zeroInfinityAngle p) =
      (p : ℂ) := by
  apply Complex.ext
  · change zeroInfinityRadius p + zeroInfinityRadius p * Real.cos (zeroInfinityAngle p) = p.re
    rw [cos_zeroInfinityAngle p hp, mul_div_cancel₀ _ (zeroInfinityRadius_pos p hp).ne']
    ring
  · change zeroInfinityRadius p * Real.sin (zeroInfinityAngle p) = p.im
    rw [sin_zeroInfinityAngle p hp, mul_div_cancel₀ _ (zeroInfinityRadius_pos p hp).ne']

theorem circleCurve_zeroInfinity_real_endpoint (p : ℍ) :
    circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p) Real.pi = 0 := by
  apply Complex.ext <;> simp [circleCurve]

end WP.Geometry.HyperbolicGaussBonnet
