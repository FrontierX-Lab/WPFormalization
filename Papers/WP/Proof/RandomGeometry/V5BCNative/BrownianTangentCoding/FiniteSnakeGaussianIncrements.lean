import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeGaussianSource
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The literal mean, lifetime covariance, and increment distribution of the
finite-snake Gaussian coordinate law. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp

namespace WP.V5.Brownian.TangentCoding

private instance isGaussian_finiteSnakeGaussianFamily {T : ℝ} (e : C(ℝ, ℝ))
    (J : Finset (Icc 0 T)) : IsGaussian (finiteSnakeGaussianFamily e J) := by
  rw [finiteSnakeGaussianFamily,
    show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

/-- The coordinate process is Gaussian under its literal fixed-lifetime law. -/
theorem isGaussianProcess_finiteSnakeGaussianCoordinateLaw {T : ℝ} (hT : 0 ≤ T)
    (e : C(ℝ, ℝ)) (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) :
    IsGaussianProcess (fun (t : Icc 0 T) (z : Icc 0 T → ℝ) ↦ z t)
      (finiteSnakeGaussianCoordinateLaw hT e he).toMeasure where
  hasGaussianLaw J := (finiteSnakeGaussianCoordinateLaw_restrict hT e he J).hasGaussianLaw

private theorem integral_eval_finiteSnakeGaussianFamily {T : ℝ} (e : C(ℝ, ℝ))
    (J : Finset (Icc 0 T)) (s : J) : ∫ z, z s ∂(finiteSnakeGaussianFamily e J) = 0 := by
  rw [finiteSnakeGaussianFamily, integral_map_equiv]
  change ∫ z : EuclideanSpace ℝ J, z s ∂(multivariateGaussian 0 (finiteSnakeCovariance e J)) = 0
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) s).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).toContinuousLinearMap
  change ∫ z, L z ∂(multivariateGaussian 0 (finiteSnakeCovariance e J)) = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

/-- Each label has conditional mean zero for the fixed lifetime path. -/
theorem integral_eval_finiteSnakeGaussianCoordinateLaw {T : ℝ} (hT : 0 ≤ T)
    (e : C(ℝ, ℝ)) (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (s : Icc 0 T) :
    ∫ z, z s ∂(finiteSnakeGaussianCoordinateLaw hT e he).toMeasure = 0 := by
  classical
  let J : Finset (Icc 0 T) := {s}
  let i : J := ⟨s, Finset.mem_singleton_self s⟩
  have h := finiteSnakeGaussianCoordinateLaw_restrict hT e he J
  change ∫ z, ((fun w : J → ℝ => w i) ∘ J.restrict) z ∂(finiteSnakeGaussianCoordinateLaw hT e he).toMeasure = 0
  rw [h.integral_comp (Measurable.aestronglyMeasurable (by fun_prop))]
  exact integral_eval_finiteSnakeGaussianFamily e J i

/-- The two-time covariance of the original coordinate labels is the same
interval minimum used in the finite-tree coding. -/
theorem covariance_eval_finiteSnakeGaussianCoordinateLaw {T : ℝ} (hT : 0 ≤ T)
    (e : C(ℝ, ℝ)) (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (s t : Icc 0 T) :
    cov[fun z ↦ z s, fun z ↦ z t; (finiteSnakeGaussianCoordinateLaw hT e he).toMeasure] =
      finiteLifetimeCovariance e s t := by
  classical
  let J : Finset (Icc 0 T) := {s, t}
  let i : J := ⟨s, by simp [J]⟩
  let j : J := ⟨t, by simp [J]⟩
  have h := finiteSnakeGaussianCoordinateLaw_restrict hT e he J
  have hMap := covariance_map (X := fun w : J → ℝ => w i) (Y := fun w : J → ℝ => w j)
    (Measurable.aestronglyMeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop)) h.aemeasurable
  rw [h.map_eq] at hMap
  exact hMap.symm.trans (covariance_eval_finiteSnakeGaussianFamily e he J i j)

/-- Each label difference has exactly the centered Gaussian law with the
lifetime-tree distance as variance, including pairs in the same tree fibre. -/
theorem hasLaw_sub_finiteSnakeGaussianCoordinateLaw {T : ℝ} (hT : 0 ≤ T)
    (e : C(ℝ, ℝ)) (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (s t : Icc 0 T) :
    HasLaw (fun z : Icc 0 T → ℝ ↦ z s - z t)
      (gaussianReal 0 (e s + e t - 2 * finiteLifetimeCovariance e s t).toNNReal)
      (finiteSnakeGaussianCoordinateLaw hT e he).toMeasure := by
  have hG := isGaussianProcess_finiteSnakeGaussianCoordinateLaw hT e he
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hSub := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  refine ⟨hSub.aemeasurable, ?_⟩
  rw [hSub.map_eq_gaussianReal, integral_sub (hG.hasGaussianLaw_eval s).integrable
    (hG.hasGaussianLaw_eval t).integrable,
    integral_eval_finiteSnakeGaussianCoordinateLaw, integral_eval_finiteSnakeGaussianCoordinateLaw, sub_self]
  congr 2
  rw [← covariance_self hSub.aemeasurable, covariance_fun_sub_fun_sub hs ht hs ht,
    covariance_comm (fun z : Icc 0 T → ℝ => z t) (fun z => z s)]
  have hDiag (u : ℝ) : finiteLifetimeCovariance e u u = e u := by
    change sInf (e '' uIcc u u) = e u
    rw [uIcc_self, image_singleton, csInf_singleton]
  simp only [covariance_eval_finiteSnakeGaussianCoordinateLaw, hDiag]
  ring

end WP.V5.Brownian.TangentCoding
