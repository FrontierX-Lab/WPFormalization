import Papers.WP.Proof.Spectral.Huang.AmbientSource.IwasawaSphericalMultiplier
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventScalar
import Papers.WP.Proof.Spectral.Huang.Bump.MovingMultiplier
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalFourierPolynomial
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests

/-! The original Bruin (3.2) multiplier evaluated on the height wave at
`i`, with the complete Huang polynomial and both spectral branches. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMovingTests WP.V5.Task2.CriticalMoving
open Set MeasureTheory Polynomial
open scoped UpperHalfPlane

/-- Bruin (3.2) at `i`, evaluated on the height wave normalized to one at
`i`. The radial argument is the true hyperbolic distance. -/
def huangBruinHeightTransform (b : HuangBump) (p : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∫ z : ℍ, (radialKernel (huangPolynomialTest b (Polynomial.X*p))
    (dist UpperHalfPlane.I z):ℂ)*Complex.exp (s*(Real.log z.im:ℂ))

/-- The actual inverse Abel kernel of the whole polynomial has precisely its
original complex Fourier multiplier in the classical normalization. -/
theorem huangBruinHeightTransform_eq_polynomial (b : HuangBump) (p : Polynomial ℝ) (r : ℂ) :
    huangBruinHeightTransform b p ((1/2:ℂ)+Complex.I*r) =
      (Polynomial.X*p).eval₂ (algebraMap ℝ ℂ) ((traceMovingMultiplier b).f r) := by
  obtain ⟨L,hL,hM,hTests⟩ := huang_original_convolution_bounds b
  let f := huangPolynomialTest b (Polynomial.X*p)
  let T := ((Polynomial.X*p).natDegree:ℝ)*L
  have hTest := polynomial_test_admissible b L _ (zero_le_one.trans hL) hM hTests
    (Polynomial.X*p) (Polynomial.X*p).natDegree le_rfl
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f huangPolynomialTest
    refine ContDiff.sum (fun j _ => contDiff_const.mul ?_)
    by_cases hj : j=0
    · simp [huangConvolutionTest,hj,contDiff_const]
    · exact (WP.V5.Spectral.ShiftedFourier.actual_convolution_test_smooth_compact b j
        (Nat.one_le_iff_ne_zero.mpr hj)).2
  have hSupport : HasCompactSupport f := by
    have hS : Function.support f ⊆ Icc (-T) T := by
      intro x hx
      apply abs_le.mp
      exact le_of_not_gt (fun h => hx (hTest.2.2.2.2.2 x h))
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hS isClosed_Icc)
  have hf : ∀ u > T, f u = 0 := fun u hu => hTest.2.2.2.2.2 u (hu.trans_le (le_abs_self u))
  rw [huangBruinHeightTransform,
    (actual_abel_spherical_multiplier_at_i f hSmooth hSupport hTest.2.2.2.1 T hf r).2]
  have hFourier (F : ℝ → ℝ) :
      (∫ u : ℝ, (F u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ))) = huangSourceFourierComplex F r := by
    unfold huangSourceFourierComplex
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    change (F u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ)) = Complex.exp (-(r*(u:ℂ))*Complex.I)*(F u:ℂ)
    rw [show -Complex.I*r*(u:ℂ) = -(r*(u:ℂ))*Complex.I by ring,mul_comm]
  rw [hFourier,huang_original_polynomial_fourier b _ (by simp),← hFourier]
  rfl

/-- Choice of the Bruin parameter for the same nonnegative Laplace energy.
The two possible signs give the same multiplier for an even test. -/
theorem huangBruin_parameter_energy (ell : ℝ) :
    let s := (1/2:ℂ)+Complex.I*laplaceParameter ell
    s*(1-s) = (ell:ℂ) := by
  dsimp only
  have hSq : laplaceParameter ell^2 = ((ell-1/4:ℝ):ℂ) := by
    by_cases h : 1/4 ≤ ell
    · rw [laplaceParameter_of_ge ell h,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h)]
    · have h' : ell ≤ 1/4 := (lt_of_not_ge h).le
      rw [laplaceParameter_of_le ell h',mul_pow,Complex.I_sq,← Complex.ofReal_pow,
        Real.sq_sqrt (sub_nonneg.mpr h'),neg_one_mul,← Complex.ofReal_neg]
      congr 1
      ring
  calc
    _ = (1/4:ℂ)-Complex.I^2*laplaceParameter ell^2 := by ring
    _ = (1/4:ℂ)+laplaceParameter ell^2 := by rw [Complex.I_sq]; ring
    _ = _ := by rw [hSq]; push_cast; ring

/-- On the continuous spectrum, the Bruin height transform has exactly
the real polynomial weight at the original real coordinate. -/
theorem huangBruinHeightTransform_real (b : HuangBump) (p : Polynomial ℝ) (r : ℝ) :
    huangBruinHeightTransform b p ((1/2:ℂ)+(r:ℂ)*Complex.I) =
      (((Polynomial.X*p).eval (((traceMovingMultiplier b).f (r:ℂ)).re):ℝ):ℂ) := by
  rw [mul_comm (r:ℂ) Complex.I,huangBruinHeightTransform_eq_polynomial]
  have hR : (traceMovingMultiplier b).f (r:ℂ) =
      ((((traceMovingMultiplier b).f (r:ℂ)).re:ℝ):ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,f_real_im_zero]
  rw [hR]
  exact Polynomial.eval₂_at_apply (p := Polynomial.X*p) (algebraMap ℝ ℂ) _

/-- The same height transform has the actual closed-Laplace scalar at
both ordinary and exceptional discrete energies. -/
theorem huangBruinHeightTransform_energy (b : HuangBump) (p : Polynomial ℝ) (ell : ℝ) :
    huangBruinHeightTransform b p ((1/2:ℂ)+Complex.I*laplaceParameter ell) =
      (((Polynomial.X*p).eval (laplaceValue (traceMovingMultiplier b) ell):ℝ):ℂ) := by
  rw [huangBruinHeightTransform_eq_polynomial]
  have hI : ((traceMovingMultiplier b).f (laplaceParameter ell)).im = 0 := by
    by_cases h : 1/4 ≤ ell
    · rw [laplaceParameter_of_ge ell h,f_real_im_zero]
    · rw [laplaceParameter_of_le ell (lt_of_not_ge h).le,coordinate_fourier,Complex.ofReal_im]
  have hR : (traceMovingMultiplier b).f (laplaceParameter ell) =
      (laplaceValue (traceMovingMultiplier b) ell:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,hI]
  rw [hR]
  exact Polynomial.eval₂_at_apply (p := Polynomial.X*p) (algebraMap ℝ ℂ) _

end WP.V5.AmbientSpectral
