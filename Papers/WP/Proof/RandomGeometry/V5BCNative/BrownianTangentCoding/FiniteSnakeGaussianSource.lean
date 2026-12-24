import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeCovariance
import Vendor.StandardWiener.KolmogorovExtension4.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The actual conditional finite snake-label law for a fixed nonnegative
lifetime path, using the original contour times and covariance. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp

namespace WP.V5.Brownian.TangentCoding

private theorem finiteSnakeCovariance_submatrix {T : ℝ} (e : C(ℝ, ℝ))
    {I J : Finset (Icc 0 T)} (hJI : J ⊆ I) :
    (finiteSnakeCovariance e I).submatrix (fun j : J => ⟨j.val, hJI j.property⟩)
      (fun j : J => ⟨j.val, hJI j.property⟩) = finiteSnakeCovariance e J := rfl

/-- The original centered Gaussian distribution of the labels at each
finite set of contour times, before selecting a continuous modification. -/
def finiteSnakeGaussianFamily {T : ℝ} (e : C(ℝ, ℝ)) (J : Finset (Icc 0 T)) :
    Measure (J → ℝ) :=
  (multivariateGaussian 0 (finiteSnakeCovariance e J)).map
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm

instance finiteSnakeGaussianFamily_probability {T : ℝ} (e : C(ℝ, ℝ))
    (J : Finset (Icc 0 T)) : IsProbabilityMeasure (finiteSnakeGaussianFamily e J) := by
  unfold finiteSnakeGaussianFamily
  infer_instance

/-- The covariance read by the conditional finite Gaussian labels is the
minimum of the same lifetime on the interval between the two times. -/
theorem covariance_eval_finiteSnakeGaussianFamily {T : ℝ} (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (J : Finset (Icc 0 T)) (s t : J) :
    cov[fun x ↦ x s, fun x ↦ x t; finiteSnakeGaussianFamily e J] =
      finiteLifetimeCovariance e (s.val : ℝ) (t.val : ℝ) := by
  rw [finiteSnakeGaussianFamily, covariance_map_equiv]
  exact covariance_eval_multivariateGaussian (finiteSnakeCovariance_posSemidef e he J) s t

/-- Restricting the finite Gaussian law preserves the same lifetime kernel. -/
theorem finiteSnakeGaussianFamily_isProjective {T : ℝ} (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) :
    IsProjectiveMeasureFamily (α := fun _ : Icc (0 : ℝ) T => ℝ)
      (finiteSnakeGaussianFamily (T := T) e) := by
  intro I J hJI
  nth_rw 2 [finiteSnakeGaussianFamily]
  rw [Measure.map_map]
  · have hRestriction : (Finset.restrict₂ (π := fun _ => ℝ) hJI ∘
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext z j
      simp
    rw [hRestriction]
    have hGaussian : MeasurePreserving (EuclideanSpace.restrict₂ hJI)
        (multivariateGaussian 0 (finiteSnakeCovariance e I))
        (multivariateGaussian 0 (finiteSnakeCovariance e J)) := by
      simpa only [map_zero, finiteSnakeCovariance_submatrix e hJI] using
        measurePreserving_restrict₂_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
          (finiteSnakeCovariance_posSemidef e he I) hJI
    have hRead : MeasurePreserving ofLp (multivariateGaussian 0 (finiteSnakeCovariance e J))
        (finiteSnakeGaussianFamily e J) := ⟨by fun_prop, rfl⟩
    exact (hRead.comp hGaussian).map_eq.symm
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- The projective law of the actual conditional Gaussian coordinate labels. -/
def finiteSnakeGaussianCoordinateLaw {T : ℝ} (hT : 0 ≤ T) (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) : ProbabilityMeasure (Icc 0 T → ℝ) := by
  let _ : Nonempty (Icc 0 T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact ⟨projectiveLimit (finiteSnakeGaussianFamily e) (finiteSnakeGaussianFamily_isProjective e he),
    isProbabilityMeasure_projectiveLimit (finiteSnakeGaussianFamily_isProjective e he)⟩

/-- Every coordinate marginal reads the original centered Gaussian with the
finite lifetime covariance on that same path. -/
theorem finiteSnakeGaussianCoordinateLaw_restrict {T : ℝ} (hT : 0 ≤ T) (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (J : Finset (Icc 0 T)) :
    HasLaw J.restrict (finiteSnakeGaussianFamily e J) (finiteSnakeGaussianCoordinateLaw hT e he).toMeasure :=
  ⟨J.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit (finiteSnakeGaussianFamily_isProjective e he) J⟩

end WP.V5.Brownian.TangentCoding
