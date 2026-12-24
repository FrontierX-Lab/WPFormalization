import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleHessian

/-! The Schur complement reads the square of the actual Hessian, with the WP normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {φ : E → ℝ} {f : E → ℂ} {x : E}

theorem rotate_left (s t : E × E) (f : E → ℂ) (x : E) :
    mixed (s.2,-s.1) t f x = Complex.I * mixed s t f x := by
  simp only [mixed,dz,rd,map_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem rotate_right (h : ContDiff ℝ ∞ φ) (s t : E × E) (x : E) :
    mixed s (t.2,-t.1) (asComplex φ) x = -Complex.I * mixed s t (asComplex φ) x := by
  rw [mixed_swap h _ s,rotate_left,map_mul,Complex.conj_I,← mixed_swap h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem area_ofReal (φ : E → ℝ) (x : E) :
    area (asComplex φ) x = (Real.exp (φ x) : ℂ) := (Complex.ofReal_exp _).symm

theorem geo_det {z : E × E} (h : Equation z f x) (s t : E × E) :
    area f x * geo z s t f x =
      mixed z z f x * mixed s t f x - mixed s z f x * mixed z t f x := by
  have he : lift z s f x * area f x = -mixed s z f x := congrFun (lift_eq z s f) x
  rw [geo,Pi.add_apply,Pi.mul_apply,h.2.2.self_of_nhds]
  linear_combination mixed z t f x * he

theorem hessian_rotate (J : E → E) (h : ContDiff ℝ ∞ φ) (u a : E) (ha : J (J a) = -a) :
    hessian J φ u (J a) x = -(mixed (pair J u) (pair J a) (asComplex φ) x).re / π := by
  rw [hessian_mixed J h,show pair J (J a) = ((pair J a).2,-(pair J a).1) from Prod.ext rfl ha,
    rotate_right h]
  simp

theorem hessian_square (J : E → E) (h : ContDiff ℝ ∞ φ) (u v a : E)
    (ha : J (J a) = -a) (he : Equation (pair J a) (asComplex φ) x) :
    2 * π ^ 2 * twoTwo (hessian J φ) (hessian J φ) u v a (J a) x =
      -4 * (area (asComplex φ) x *
        geo (pair J a) (pair J u) (pair J v) (asComplex φ) x).im := by
  rw [geo_det he,twoTwo,hessian_rotate J h a a ha, hessian_rotate J h u a ha,
    hessian_rotate J h v a ha,hessian_mixed J h,hessian_mixed J h,hessian_mixed J h,
    mixed_swap h (pair J v) (pair J a), he.2.2.self_of_nhds,area_ofReal]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
