import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeGaussianSource
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The literal mean, lifetime covariance, and increment distribution of the
plane-label Gaussian coordinate law. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp

namespace WP.V5.Brownian.TangentCoding

private instance isGaussian_planeSnakeGaussianFamily (X : C(ℝ, ℝ))
    (J : Finset (ℝ)) : IsGaussian (planeSnakeGaussianFamily X J) := by
  rw [planeSnakeGaussianFamily,
    show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

/-- The coordinate process is Gaussian under its literal fixed-lifetime law. -/
theorem isGaussianProcess_planeSnakeGaussianCoordinateLaw
    (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0) :
    IsGaussianProcess (fun (t : ℝ) (z : ℝ → ℝ) ↦ z t)
      (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure where
  hasGaussianLaw J := (planeSnakeGaussianCoordinateLaw_restrict X hX h0 J).hasGaussianLaw

private theorem integral_eval_planeSnakeGaussianFamily (X : C(ℝ, ℝ))
    (J : Finset (ℝ)) (s : J) : ∫ z, z s ∂(planeSnakeGaussianFamily X J) = 0 := by
  rw [planeSnakeGaussianFamily, integral_map_equiv]
  change ∫ z : EuclideanSpace ℝ J, z s ∂(multivariateGaussian 0 (planeSnakeCovariance X J)) = 0
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) s).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).toContinuousLinearMap
  change ∫ z, L z ∂(multivariateGaussian 0 (planeSnakeCovariance X J)) = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

/-- Each label has conditional mean zero for the fixed lifetime path. -/
theorem integral_eval_planeSnakeGaussianCoordinateLaw
    (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0) (s : ℝ) :
    ∫ z, z s ∂(planeSnakeGaussianCoordinateLaw X hX h0).toMeasure = 0 := by
  classical
  let J : Finset (ℝ) := {s}
  let i : J := ⟨s, Finset.mem_singleton_self s⟩
  have h := planeSnakeGaussianCoordinateLaw_restrict X hX h0 J
  change ∫ z, ((fun w : J → ℝ => w i) ∘ J.restrict) z ∂(planeSnakeGaussianCoordinateLaw X hX h0).toMeasure = 0
  rw [h.integral_comp (Measurable.aestronglyMeasurable (by fun_prop))]
  exact integral_eval_planeSnakeGaussianFamily X J i

/-- The two-time covariance of the original coordinate labels is the same
interval minimum used in the plane-tree coding. -/
theorem covariance_eval_planeSnakeGaussianCoordinateLaw
    (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0) (s t : ℝ) :
    cov[fun z ↦ z s, fun z ↦ z t; (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure] =
      planeLifetimeCovariance X s t := by
  classical
  let J : Finset (ℝ) := {s, t}
  let i : J := ⟨s, by simp [J]⟩
  let j : J := ⟨t, by simp [J]⟩
  have h := planeSnakeGaussianCoordinateLaw_restrict X hX h0 J
  have hMap := covariance_map (X := fun w : J → ℝ => w i) (Y := fun w : J → ℝ => w j)
    (Measurable.aestronglyMeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop)) h.aemeasurable
  rw [h.map_eq] at hMap
  exact hMap.symm.trans (covariance_eval_planeSnakeGaussianFamily X hX h0 J i j)

/-- Each label difference has exactly the centered Gaussian law with the
lifetime-tree distance as variance, including pairs in the same tree fibre. -/
theorem hasLaw_sub_planeSnakeGaussianCoordinateLaw
    (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0) (s t : ℝ) :
    HasLaw (fun z : ℝ → ℝ ↦ z s - z t)
      (gaussianReal 0 (X s + X t - 2 * planeLifetimeCovariance X s t).toNNReal)
      (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure := by
  have hG := isGaussianProcess_planeSnakeGaussianCoordinateLaw X hX h0
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hSub := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  refine ⟨hSub.aemeasurable, ?_⟩
  rw [hSub.map_eq_gaussianReal, integral_sub (hG.hasGaussianLaw_eval s).integrable
    (hG.hasGaussianLaw_eval t).integrable,
    integral_eval_planeSnakeGaussianCoordinateLaw, integral_eval_planeSnakeGaussianCoordinateLaw, sub_self]
  congr 2
  rw [← covariance_self hSub.aemeasurable, covariance_fun_sub_fun_sub hs ht hs ht,
    covariance_comm (fun z : ℝ → ℝ => z t) (fun z => z s)]
  simp only [covariance_eval_planeSnakeGaussianCoordinateLaw, planeLifetimeCovariance_self]
  ring

end WP.V5.Brownian.TangentCoding
