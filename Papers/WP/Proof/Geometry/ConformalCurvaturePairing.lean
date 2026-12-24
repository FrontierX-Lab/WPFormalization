import Papers.WP.Proof.Geometry.ConformalCurvature
import Papers.WP.Proof.Analysis.Cohomology.CurvaturePairing

/-! Actual metric-independent de Rham class and normalized Bochner integral on
the unchanged O(1). This does not assert an integral topological Chern class. -/

noncomputable section
open MeasureTheory
open scoped ContDiff Topology Manifold

namespace WP.Geometry.ConformalChern
open ProjectiveNodal ProjectiveDeRham ProjectiveStokes FubiniStudy

theorem projectiveIntegral_eq_either_chart (w : atlasForms 2) (i : Bool) :
    projectiveIntegral w = ∫ z : ℂ, formDensity w i z := by
  cases i
  · exact projectiveIntegral_eq_finite_chart w
  · rw [projectiveIntegral_eq_finite_chart]
    calc
      _ = ∫ z : ℂ, (‖z‖⁻¹ ^ 4 : ℝ) • formDensity w true z⁻¹ := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
        exact formDensity_overlap w z hz
      _ = _ := ComplexInversion.integral_inverse _

theorem formDensity_either_integrable (w : atlasForms 2) (i : Bool) :
    Integrable (formDensity w i) := by
  cases i
  · exact formDensity_finite_integrable w
  · apply (ComplexInversion.integrable_inverse_iff _).1
    apply (formDensity_finite_integrable w).congr
    filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    exact formDensity_overlap w z hz

theorem conformalCurvature_normalized_pairing (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    normalizedPairing (twoClass (conformalCurvature φ hφ)) = 1 := by
  rw [conformalCurvature_same_class]
  exact normalizedPairing_curvatureClass

theorem conformalCurvature_actual_integral (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    (∫ z : ℂ, Complex.I / (2 * Real.pi) *
      globalTensorPatchPullback (conformalCurvature φ hφ) i z ![1, Complex.I]) = 1 := by
  simp_rw [globalTensorPatchPullback_eq]
  rw [integral_const_mul]
  change Complex.I / (2 * Real.pi) * (∫ z : ℂ, formDensity (conformalCurvature φ hφ) i z) = 1
  rw [← projectiveIntegral_eq_either_chart]
  exact conformalCurvature_normalized_pairing φ hφ

theorem conformalCurvature_local_integral (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    (∫ z : ℂ, Complex.I / (2 * Real.pi) *
      extDeriv (scalarLineForm (conformalCoefficient (scalarChart φ i))) z ![1, Complex.I]) = 1 := by
  simpa only [conformalCurvature_actual_pullback] using conformalCurvature_actual_integral φ hφ i

theorem conformalCurvature_actual_integrable (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    Integrable (fun z : ℂ => Complex.I / (2 * Real.pi) *
      globalTensorPatchPullback (conformalCurvature φ hφ) i z ![1, Complex.I]) := by
  simp_rw [globalTensorPatchPullback_eq]
  exact (formDensity_either_integrable (conformalCurvature φ hφ) i).const_mul _

theorem conformalCurvature_class_ne_zero (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    twoClass (conformalCurvature φ hφ) ≠ 0 := by
  rw [conformalCurvature_same_class]
  exact curvatureClass_ne_zero

end WP.Geometry.ConformalChern
