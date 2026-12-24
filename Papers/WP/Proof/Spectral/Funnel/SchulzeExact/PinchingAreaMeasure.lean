import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact measure transport for the radial area coordinate. This applies to
all measurable integrands used in the original L² spaces. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

/-- For positive waist, the true radial Fermi area becomes fixed Lebesgue
measure on the signed area line. -/
theorem positive_pinching_radial_measure_preserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (fun r : ℝ => ell * Real.sinh r)
      (volume.withDensity (fun r : ℝ => ENNReal.ofReal (ell * Real.cosh r))) volume := by
  let g (r : ℝ) := ell * Real.sinh r
  let d (r : ℝ) := ENNReal.ofReal (ell * Real.cosh r)
  have hgCont : Continuous g := Real.continuous_sinh.const_mul ell
  have hgSurj : Function.Surjective g := by
    intro y
    refine ⟨Real.arsinh (y / ell),?_⟩
    dsimp only [g]
    rw [Real.sinh_arsinh,mul_div_cancel₀ _ hell.ne']
  have hgInj : Function.Injective g := by
    intro x y h
    change ell * Real.sinh x = ell * Real.sinh y at h
    exact Real.sinh_injective (mul_left_cancel₀ hell.ne' h)
  refine ⟨hgCont.measurable,?_⟩
  apply Measure.ext
  intro U hU
  let V := g ⁻¹' U
  have hV : MeasurableSet V := hgCont.measurable hU
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hV
    (fun r _ => ((Real.hasDerivAt_sinh r).const_mul ell).hasDerivWithinAt)
    hgInj.injOn (fun _ => (1 : ℝ≥0∞))
  rw [show g '' V = U from Set.image_preimage_eq U hgSurj,setLIntegral_one] at hJac
  simp only [mul_one,abs_of_nonneg (mul_nonneg hell.le (Real.cosh_pos _).le)] at hJac
  rw [Measure.map_apply hgCont.measurable hU,withDensity_apply d hV]
  exact hJac.symm

/-- At zero waist the true cusp measure becomes the same Lebesgue measure
restricted to the positive area line. -/
theorem zero_pinching_radial_measure_preserving :
    MeasurePreserving (fun y : ℝ => y⁻¹)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun y : ℝ => ENNReal.ofReal ((y ^ 2)⁻¹)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  let f (y : ℝ) := y⁻¹
  let d (y : ℝ) := ENNReal.ofReal ((y ^ 2)⁻¹)
  have hf : Measurable f := measurable_id.inv
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro U hU
  let V := (f ⁻¹' U) ∩ Ioi (0 : ℝ)
  have hV : MeasurableSet V := (hf hU).inter measurableSet_Ioi
  have hImage : f '' V = U ∩ Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y,⟨hyU,hyPos⟩,rfl⟩
      refine ⟨hyU,?_⟩
      change 0 < y⁻¹
      exact inv_pos.mpr (show 0 < y from hyPos)
    · rintro ⟨hxU,hxPos⟩
      refine ⟨x⁻¹,⟨?_,?_⟩,inv_inv x⟩
      · change (x⁻¹)⁻¹ ∈ U
        rwa [inv_inv]
      · change 0 < x⁻¹
        exact inv_pos.mpr (show 0 < x from hxPos)
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hV
    (fun y hy => (hasDerivAt_inv (ne_of_gt hy.2)).hasDerivWithinAt)
    inv_injective.injOn (fun _ => (1 : ℝ≥0∞))
  rw [hImage,setLIntegral_one] at hJac
  have hAbs (y : ℝ) : |(y ^ 2)⁻¹| = (y ^ 2)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y))
  simp only [mul_one,abs_neg,hAbs] at hJac
  rw [Measure.map_apply hf hU,withDensity_apply d (hf hU),
    Measure.restrict_restrict (hf hU),Measure.restrict_apply hU]
  simpa only [d,V] using hJac.symm

end WP.V5.Spectral.SchulzeExact
