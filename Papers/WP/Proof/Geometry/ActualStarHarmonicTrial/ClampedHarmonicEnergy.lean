import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.HarmonicCorrectionAlgebra

/-! Exact energy of the constructed weak-H1 harmonic clamp, including its
constant extensions. Physical radial weight is ell*cosh(r), angular period
is one, and the full conductance is ell / integral_{-R}^{R} sech. -/

noncomputable section
open Set MeasureTheory
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets

theorem complexHarmonicCylinder_coordinate_derivatives (R : ℝ) (p q : ℂ) (x : Plane) :
    cylinderDX (complexHarmonicCylinder R p q) x = deriv (complexHarmonicRadial R p q) x.1 ∧
      cylinderDY (complexHarmonicCylinder R p q) x = 0 := by
  have h0 := hasDerivAt_complexHarmonicRadial R p q x.1
  have h := h0.hasFDerivAt.comp x hasFDerivAt_fst
  constructor
  · change fderiv ℝ (complexHarmonicRadial R p q ∘ Prod.fst) x (1, 0) = _
    rw [h.fderiv, h0.deriv]
    simp
  · change fderiv ℝ (complexHarmonicRadial R p q ∘ Prod.fst) x (0, 1) = _
    rw [h.fderiv]
    simp

theorem clampedComplexHarmonic_density (ell R : ℝ) (p q : ℂ) (x : Plane) :
    cylinderWeakPhysicalDensity ell (clampedComplexHarmonicDX R p q)
      (clampedComplexHarmonicDY R p q) x =
      (Ioc (-R) R).indicator
        (fun r => ell * Real.cosh r * ‖deriv (complexHarmonicRadial R p q) r‖ ^ 2) x.1 := by
  have hd := complexHarmonicCylinder_coordinate_derivatives R p q x
  unfold cylinderWeakPhysicalDensity clampedComplexHarmonicDX clampedComplexHarmonicDY cylinderGlue
  rw [hd.1, hd.2]
  by_cases hL : x.1 ≤ -R
  · rw [indicator_of_notMem (show x.1 ∉ Ioc (-R) R from
      fun h => not_lt_of_ge hL h.1)]
    by_cases hU : x.1 ≤ R
    · simp only [ite_eq_left hU, ite_eq_left hL, Pi.zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    · simp only [ite_eq_right hU, Pi.zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
  · by_cases hU : x.1 ≤ R
    · rw [indicator_of_mem (show x.1 ∈ Ioc (-R) R from ⟨not_le.mp hL, hU⟩)]
      simp only [ite_eq_left hU, ite_eq_right hL, Pi.zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    · rw [indicator_of_notMem (show x.1 ∉ Ioc (-R) R from fun h => hU h.2)]
      simp only [ite_eq_right hU, Pi.zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]

end WP.V5.Stage1.FermiCollar
