import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Stage1.CuspCoordinate

/-- Exact pushforward of the EXISTING Poincare measure restricted to a
Borel set. This is a proved coordinate dictionary, not a new area object. -/
theorem coordinate_area_measure (S : Set ℍ) (_hS : MeasurableSet S) :
    Measure.map UpperHalfPlane.coe ((volume : Measure ℍ).restrict S) =
      ((volume : Measure ℂ).restrict (UpperHalfPlane.coe '' S)).withDensity
        (fun w : ℂ => ENNReal.ofReal (1/w.im^2)) := by
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply UpperHalfPlane.measurable_coe hT,
    Measure.restrict_apply (UpperHalfPlane.measurable_coe hT),
    withDensity_apply _ hT,
    Measure.restrict_restrict hT, UpperHalfPlane.volume_eq_lintegral]
  have he : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' T ∩ S) =
      T ∩ UpperHalfPlane.coe '' S := by
    ext w
    constructor
    · rintro ⟨z,⟨hz,hzS⟩,rfl⟩
      exact ⟨hz,⟨z,hzS,rfl⟩⟩
    · rintro ⟨hT,⟨z,hzS,rfl⟩⟩
      exact ⟨z,⟨hT,hzS⟩,rfl⟩
  rw [he]
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal]

/-- The actual area-density formula for arbitrary nonnegative Borel tests
on the same coordinate image, including periodic weights. -/
theorem coordinate_area_lintegral (S : Set ℍ) (hS : MeasurableSet S)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in S, f (z : ℂ)) =
      ∫⁻ w in UpperHalfPlane.coe '' S, ENNReal.ofReal (1/w.im^2) * f w := by
  rw [← lintegral_map hf UpperHalfPlane.measurable_coe,
    coordinate_area_measure S hS,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

/-- The real coordinate integral is also exact, without an implicit
integrability premise. The existing Bochner convention is respected on
both sides through the proved measurable embedding and density map. -/
theorem coordinate_area_integral (S : Set ℍ) (hS : MeasurableSet S)
    (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ z in S, f (z : ℂ)) =
      ∫ w in UpperHalfPlane.coe '' S, (1/w.im^2) * f w := by
  rw [← integral_map UpperHalfPlane.measurable_coe.aemeasurable hf.aestronglyMeasurable,
    coordinate_area_measure S hS,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp (w : ℂ) : 0 ≤ 1/w.im^2 := by positivity
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

end WP.V5.Stage1.CuspCoordinate
