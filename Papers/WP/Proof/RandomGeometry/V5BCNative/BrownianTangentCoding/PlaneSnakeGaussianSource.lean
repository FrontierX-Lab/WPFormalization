import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeCovariance
import Vendor.StandardWiener.KolmogorovExtension4.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The original Gaussian plane labels on all real contour times, with
the exterior-tail covariance for times of opposite sign. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory WithLp

namespace WP.V5.Brownian.TangentCoding

def planeSnakeGaussianFamily (X : C(ℝ, ℝ)) (J : Finset ℝ) : Measure (J → ℝ) :=
  (multivariateGaussian 0 (planeSnakeCovariance X J)).map
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm

instance planeSnakeGaussianFamily_probability (X : C(ℝ, ℝ))
    (J : Finset ℝ) : IsProbabilityMeasure (planeSnakeGaussianFamily X J) := by
  unfold planeSnakeGaussianFamily
  infer_instance

theorem covariance_eval_planeSnakeGaussianFamily (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    (h0 : X 0 = 0) (J : Finset ℝ) (s t : J) :
    cov[fun z ↦ z s, fun z ↦ z t; planeSnakeGaussianFamily X J] = planeLifetimeCovariance X s t := by
  rw [planeSnakeGaussianFamily, covariance_map_equiv]
  exact covariance_eval_multivariateGaussian (planeSnakeCovariance_posSemidef X hX h0 J) s t

theorem planeSnakeGaussianFamily_isProjective (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    (h0 : X 0 = 0) : IsProjectiveMeasureFamily (α := fun _ : ℝ => ℝ)
      (planeSnakeGaussianFamily X) := by
  intro I J hJI
  nth_rw 2 [planeSnakeGaussianFamily]
  rw [Measure.map_map]
  · have hRestriction : (Finset.restrict₂ (π := fun _ => ℝ) hJI ∘
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext z j
      simp
    rw [hRestriction]
    have hSubmatrix : (planeSnakeCovariance X I).submatrix (fun j : J => ⟨j.val, hJI j.property⟩)
        (fun j : J => ⟨j.val, hJI j.property⟩) = planeSnakeCovariance X J := rfl
    have hGaussian : MeasurePreserving (EuclideanSpace.restrict₂ hJI)
        (multivariateGaussian 0 (planeSnakeCovariance X I))
        (multivariateGaussian 0 (planeSnakeCovariance X J)) := by
      simpa only [map_zero, hSubmatrix] using
        measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
          (planeSnakeCovariance_posSemidef X hX h0 I) hJI
    have hRead : MeasurePreserving ofLp (multivariateGaussian 0 (planeSnakeCovariance X J))
        (planeSnakeGaussianFamily X J) := ⟨by fun_prop, rfl⟩
    exact (hRead.comp hGaussian).map_eq.symm
  · exact Finset.measurable_restrict₂ _
  · fun_prop

def planeSnakeGaussianCoordinateLaw (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    (h0 : X 0 = 0) : ProbabilityMeasure (ℝ → ℝ) :=
  ⟨projectiveLimit (planeSnakeGaussianFamily X) (planeSnakeGaussianFamily_isProjective X hX h0),
    isProbabilityMeasure_projectiveLimit (planeSnakeGaussianFamily_isProjective X hX h0)⟩

/-- All finite observations have the original conditional plane covariance. -/
theorem planeSnakeGaussianCoordinateLaw_restrict (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    (h0 : X 0 = 0) (J : Finset ℝ) :
    HasLaw J.restrict (planeSnakeGaussianFamily X J) (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure :=
  ⟨J.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit (planeSnakeGaussianFamily_isProjective X hX h0) J⟩

end WP.V5.Brownian.TangentCoding
