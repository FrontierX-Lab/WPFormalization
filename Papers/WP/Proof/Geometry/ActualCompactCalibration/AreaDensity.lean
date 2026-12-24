import Papers.WP.Proof.Geometry.ActualCompactCalibration.BulkError
import Papers.WP.Proof.Geometry.CayleyAreaChange

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped UpperHalfPlane Topology
namespace WP.V5.Stage1.CompactCalibration

/-- Finite ACTUAL Mathlib Poincare volume implies integrability of the
literal y^-2 density on the same coe image. No compactness is inferred. -/
theorem actual_upper_half_plane_density_integrable
    (S : Set ℍ) (hfinite : (volume : Measure ℍ) S ≠ ⊤) :
    IntegrableOn (fun z : ℂ => 1/z.im^2) (UpperHalfPlane.coe '' S) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => 1/z.im^2)
      (volume.restrict (UpperHalfPlane.coe '' S)) :=
    (measurable_const.div (Complex.continuous_im.measurable.pow_const 2)).aestronglyMeasurable
  apply (lintegral_ofReal_ne_top_iff_integrable hm
    (Eventually.of_forall (fun z : ℂ => by positivity))).mp
  rw [UpperHalfPlane.volume_eq_lintegral S] at hfinite
  simpa only [WP.Geometry.HyperbolicArea.density_eq_ofReal] using hfinite

/-- The proved bulk error limit on a genuine finite-Poincare-area set.
An infinite periodic lift cannot be substituted for S: quotient/fundamental
region identification and periodic averaging are still separate obligations. -/
theorem actual_finite_area_cutoff_bulk_error_tendsto_zero
    (S : Set ℍ) (hS : MeasurableSet S) (hfinite : (volume : Measure ℍ) S ≠ ⊤)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) :
    Tendsto (fun n : ℕ => ∫ z in UpperHalfPlane.coe '' S,
      fderiv ℝ (cuspCutoff (n+1 : ℝ) (M n)) z Complex.I / z.im) atTop (𝓝 0) := by
  apply actual_cusp_cutoff_bulk_error_tendsto_zero
    (UpperHalfPlane.coe '' S) (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS)
    ?_ (actual_upper_half_plane_density_integrable S hfinite) M hM
  rintro z ⟨w, _, rfl⟩
  exact w.im_pos

end WP.V5.Stage1.CompactCalibration
