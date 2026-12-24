import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalGaussianMellin
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbital
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat

/-! Exact Mellin transform of each original oriented primitive repetition.
The Selberg spectral parameter and the one-orientation denominator are kept. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Real WP.Task2.CoefficientsWindows
open WP.Geometry.ActualOrientedPrimitive
open scoped MatrixGroups UpperHalfPlane

/-- The exact Gaussian transform at the unshifted Selberg parameter. -/
theorem geodesic_heat_kernel_mellin (s u : ℝ) (hs : 1<s) (hu : 0<u) :
    IntegrableOn (fun t : ℝ => exp (-(s*(s-1))*t)*(geodesicHeatKernel (t:ℂ) u).re/t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), exp (-(s*(s-1))*t)*(geodesicHeatKernel (t:ℂ) u).re/t) =
        exp (-(s-1/2)*u)/u := by
  let a := s-1/2
  let b := u/2
  let d := (2*√π)⁻¹
  have ha : 0<a := by dsimp [a]; linarith
  have hb : 0<b := half_pos hu
  have hπ : 0<√π := sqrt_pos.mpr pi_pos
  obtain ⟨hI,hM⟩ := orbital_gaussian_mellin a b ha hb
  have he (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      exp (-(s*(s-1))*t)*(geodesicHeatKernel (t:ℂ) u).re/t =
        d*(exp (-a^2*t-b^2/t)/(√t)^3) := by
    have ht0 : 0<t := ht
    have hroot : √(4*π*t)=2*√π*√t := by
      rw [Real.sqrt_mul (by positivity : 0≤4*π),Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    rw [geodesic_heat_kernel_of_real ht0,Complex.ofReal_re,hroot,←mul_div_assoc,div_div,←Real.exp_add]
    have hExpo : -(s*(s-1))*t + (-t/4-u^2/(4*t)) = -a^2*t-b^2/t := by
      dsimp [a,b]
      field_simp
      ring
    rw [hExpo]
    unfold d
    field_simp
    nlinarith [Real.sq_sqrt ht0.le]
  refine ⟨(hI.const_mul d).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (he t ht).symm)),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,hM]
  have hx : -2*a*b = -(s-1/2)*u := by dsimp [a,b]; ring
  rw [hx]
  unfold d b
  field_simp

/-- At every real s>1 each actual oriented primitive and each positive
repetition gives precisely its logarithmic Selberg Euler term. -/
theorem actual_oriented_repetition_mellin (Γ : Subgroup SL(2,ℝ))
    [IsCancelSMul Γ ℍ] (γ : Primitive Γ) (m : ℕ) (s : ℝ) (hs : 1<s) :
    let u := ((m:ℝ)+1)*length Γ γ
    IntegrableOn (fun t : ℝ =>
      exp (-(s*(s-1))*t)*(orientedRepetition Γ (geodesicHeatKernel (t:ℂ)) γ m).re/t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ),
        exp (-(s*(s-1))*t)*(orientedRepetition Γ (geodesicHeatKernel (t:ℂ)) γ m).re/t) =
        exp (-s*u)/(((m:ℝ)+1)*(1-exp (-u))) := by
  let ell := length Γ γ
  let u := ((m:ℝ)+1)*ell
  have hℓ : 0<ell := length_pos Γ γ
  have hu : 0<u := by dsimp [u]; positivity
  let D := ell/(2*Real.sinh (u/2))
  obtain ⟨hI,hM⟩ := geodesic_heat_kernel_mellin s u hs hu
  have he (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      exp (-(s*(s-1))*t)*(orientedRepetition Γ (geodesicHeatKernel (t:ℂ)) γ m).re/t =
        D*(exp (-(s*(s-1))*t)*(geodesicHeatKernel (t:ℂ) u).re/t) := by
    have ht0 : 0<t := ht
    change _ * (((ell:ℂ)/(2*(Real.sinh (u/2):ℂ)))*geodesicHeatKernel (t:ℂ) u).re/_ = _
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_div,
      geodesic_heat_kernel_of_real ht0,←Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
    unfold D
    ring
  refine ⟨(hI.const_mul D).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (he t ht).symm)),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,hM]
  change D*(exp (-(s-1/2)*u)/u) = _
  have hSinh : 2*Real.sinh (u/2) = exp (u/2)*(1-exp (-u)) := by
    rw [Real.sinh_eq]
    have hh : exp (u/2)*exp (-u) = exp (-(u/2)) := by rw [←Real.exp_add]; congr 1; ring
    rw [mul_sub,mul_one,hh]
    ring
  have hExp : exp (-(s-1/2)*u) = exp (u/2)*exp (-s*u) := by rw [←Real.exp_add]; congr 1; ring
  have hDen : 0<1-exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  have hm : 0 < (m:ℝ)+1 := by positivity
  unfold D
  rw [hSinh,hExp]
  change ell/(exp (u/2)*(1-exp (-u)))*(exp (u/2)*exp (-s*u)/(((m:ℝ)+1)*ell)) =
    exp (-s*u)/(((m:ℝ)+1)*(1-exp (-u)))
  field_simp [(Real.exp_pos (u/2)).ne',hDen.ne',hℓ.ne',hm.ne']

end WP.V5.Stage1.RegularizedHeat
