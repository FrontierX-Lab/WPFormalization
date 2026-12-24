import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeContinuousLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The Borel conditional Gaussian label law over the original lifetime,
using the same finite-dimensional covariances and a continuous realization. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private theorem measurable_finiteSnakeGaussianFamily {T : ℝ} (J : Finset (Icc 0 T)) :
    Measurable (fun e : C(ℝ, ℝ) ↦ finiteSnakeGaussianFamily e J) := by
  have hCov : Continuous (fun e : C(ℝ, ℝ) ↦ finiteSnakeCovariance e J) := by
    apply continuous_matrix
    intro s t
    change Continuous (fun e : C(ℝ, ℝ) => finiteLifetimeCovariance e (s.val : ℝ) (t.val : ℝ))
    exact continuous_finiteLifetimeCovariance.comp
      (show Continuous (fun e : C(ℝ, ℝ) => (e, ((s.val : ℝ), (t.val : ℝ)))) by fun_prop)
  let read := (MeasurableEquiv.toLp 2 (J → ℝ)).symm
  exact (Measure.measurable_map read read.measurable).comp
    (measurable_multivariateGaussian.comp (measurable_const.prodMk hCov.measurable))

/-- Lifetimes with nonnegative values and a positive Hölder exponent on the
duration interval. The fixed exponent suffices for the Brownian excursion. -/
def FiniteSnakeHolderLifetime (T : ℝ) := {e : C(ℝ, ℝ) //
  (∀ t ∈ Icc 0 T, 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)}

instance finiteSnakeHolderLifetime_measurableSpace (T : ℝ) : MeasurableSpace (FiniteSnakeHolderLifetime T) :=
  inferInstanceAs (MeasurableSpace {e : C(ℝ, ℝ) //
    (∀ t ∈ Icc 0 T, 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)})

private def finiteSnakeContinuousPathLaw {T : ℝ} (hT : 0 ≤ T) (e : FiniteSnakeHolderLifetime T) :
    ProbabilityMeasure C(Icc 0 T, ℝ) :=
  (exists_continuous_finiteSnakeGaussianLaw hT e.val e.property.1 e.property.2.choose_spec).choose

private theorem finiteSnakeContinuousPathLaw_restrict {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) (J : Finset (Icc 0 T)) :
    HasLaw (fun (z : C(Icc 0 T, ℝ)) ↦ J.restrict z) (finiteSnakeGaussianFamily e.val J)
      (finiteSnakeContinuousPathLaw hT e).toMeasure :=
  (exists_continuous_finiteSnakeGaussianLaw hT e.val e.property.1 e.property.2.choose_spec).choose_spec J

private theorem measurable_finiteSnakeCoordinateLaw {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun e : FiniteSnakeHolderLifetime T ↦
      (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hEval (e : FiniteSnakeHolderLifetime T) :
      (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure (cylinder J U) =
        finiteSnakeGaussianFamily e.val J U :=
    (show IsProjectiveLimit (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure
      (finiteSnakeGaussianFamily e.val) from
      fun I => (finiteSnakeGaussianCoordinateLaw_restrict hT e.val e.property.1 I).map_eq).measure_cylinder J hU
  simp only [hEval]
  exact ((Measure.measurable_coe hU).comp (measurable_finiteSnakeGaussianFamily J)).comp measurable_subtype_coe

private theorem finiteSnakeContinuousPathLaw_coordinates {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) :
    (finiteSnakeContinuousPathLaw hT e).toMeasure.map (fun z : C(Icc 0 T, ℝ) ↦ (z : Icc 0 T → ℝ)) =
      (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure := by
  let read (z : C(Icc 0 T, ℝ)) : Icc 0 T → ℝ := z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hContinuous : IsProjectiveLimit ((finiteSnakeContinuousPathLaw hT e).toMeasure.map read)
      (finiteSnakeGaussianFamily e.val) := by
    intro J
    rw [Measure.map_map J.measurable_restrict hRead]
    exact (finiteSnakeContinuousPathLaw_restrict hT e J).map_eq
  exact hContinuous.unique fun J => (finiteSnakeGaussianCoordinateLaw_restrict hT e.val e.property.1 J).map_eq

private theorem measurable_finiteSnakeContinuousPathLaw {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun e : FiniteSnakeHolderLifetime T ↦ (finiteSnakeContinuousPathLaw hT e).toMeasure) := by
  let _ : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let read (z : C(Icc 0 T, ℝ)) : Icc 0 T → ℝ := z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hSpace : (inferInstance : MeasurableSpace C(Icc 0 T, ℝ)) =
      MeasurableSpace.comap read (inferInstance : MeasurableSpace (Icc 0 T → ℝ)) := by
    calc
      _ = ⨆ t : Icc 0 T, (inferInstance : MeasurableSpace ℝ).comap
          (fun z : C(Icc 0 T, ℝ) => z t) := ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        change _ = (⨆ t : Icc 0 T, (inferInstance : MeasurableSpace ℝ).comap
          (fun z : Icc 0 T → ℝ => z t)).comap read
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, read]
  refine Measure.measurable_measure.mpr fun S hS => ?_
  have hS' : MeasurableSet[MeasurableSpace.comap read inferInstance] S := hSpace ▸ hS
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  have hEval (e : FiniteSnakeHolderLifetime T) :
      (finiteSnakeContinuousPathLaw hT e).toMeasure (read ⁻¹' U) =
        (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure U := by
    rw [← Measure.map_apply hRead hU, finiteSnakeContinuousPathLaw_coordinates]
  simp only [hEval]
  exact (Measure.measurable_coe hU).comp (measurable_finiteSnakeCoordinateLaw hT)

/-- The Markov kernel of the original finite-snake labels on the duration
interval. Its finite marginals are determined by the actual lifetime. -/
def finiteSnakeLabelKernel {T : ℝ} (hT : 0 ≤ T) :
    Kernel (FiniteSnakeHolderLifetime T) C(Icc 0 T, ℝ) where
  toFun e := (finiteSnakeContinuousPathLaw hT e).toMeasure
  measurable' := measurable_finiteSnakeContinuousPathLaw hT

instance finiteSnakeLabelKernel_isMarkov {T : ℝ} (hT : 0 ≤ T) : IsMarkovKernel (finiteSnakeLabelKernel hT) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (finiteSnakeContinuousPathLaw hT _).toMeasure)⟩

theorem finiteSnakeLabelKernel_restrict {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) (J : Finset (Icc 0 T)) :
    HasLaw (fun (z : C(Icc 0 T, ℝ)) ↦ J.restrict z) (finiteSnakeGaussianFamily e.val J)
      (finiteSnakeLabelKernel hT e) :=
  finiteSnakeContinuousPathLaw_restrict hT e J

/-- Extend a duration-interval path constantly beyond its two endpoints. -/
def extendDurationPath {T : ℝ} (hT : 0 ≤ T) (z : C(Icc 0 T, ℝ)) : C(ℝ, ℝ) :=
  ⟨z ∘ projIcc 0 T hT, z.continuous.comp continuous_projIcc⟩

theorem measurable_extendDurationPath {T : ℝ} (hT : 0 ≤ T) :
    Measurable (extendDurationPath hT) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (projIcc 0 T hT t)

/-- The same finite-snake label law on real-time continuous paths, with
constant extensions outside the original duration. -/
def finiteSnakeRealLabelKernel {T : ℝ} (hT : 0 ≤ T) :
    Kernel (FiniteSnakeHolderLifetime T) C(ℝ, ℝ) :=
  (finiteSnakeLabelKernel hT).map (extendDurationPath hT)

instance finiteSnakeRealLabelKernel_isMarkov {T : ℝ} (hT : 0 ≤ T) :
    IsMarkovKernel (finiteSnakeRealLabelKernel hT) :=
  Kernel.IsMarkovKernel.map _ (measurable_extendDurationPath hT)

/-- The continuous kernel supplies exactly the finite-side Gaussian input
used in the measured tangent coupling. -/
theorem finiteSnakeRealLabelKernel_moments {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) :
    IsGaussianProcess (fun (t : Icc 0 T) (z : C(ℝ, ℝ)) ↦ z t) (finiteSnakeRealLabelKernel hT e) ∧
    (∀ t ∈ Icc 0 T, (∫ z, z t ∂(finiteSnakeRealLabelKernel hT e)) = 0) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      cov[fun z ↦ z s, fun z ↦ z t; finiteSnakeRealLabelKernel hT e] = finiteLifetimeCovariance e.val s t := by
  let read (z : C(ℝ, ℝ)) : Icc 0 T → ℝ := fun t => z t
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval _
  have hReadComp : read ∘ extendDurationPath hT = fun z : C(Icc 0 T, ℝ) => (z : Icc 0 T → ℝ) := by
    funext z t
    change z (projIcc 0 T hT (t : ℝ)) = z t
    rw [projIcc_of_mem hT t.property]
  have hLaw : (finiteSnakeRealLabelKernel hT e).map read =
      (finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).toMeasure := by
    rw [finiteSnakeRealLabelKernel, Kernel.map_apply _ (measurable_extendDurationPath hT),
      Measure.map_map hRead (measurable_extendDurationPath hT), hReadComp]
    exact finiteSnakeContinuousPathLaw_coordinates hT e
  refine ⟨⟨fun J => ?_⟩, ?_, ?_⟩
  · have hG := (isGaussianProcess_finiteSnakeGaussianCoordinateLaw hT e.val e.property.1).hasGaussianLaw J
    refine ⟨(J.measurable_restrict.comp hRead).aemeasurable, ?_⟩
    have hMap := hG.isGaussian_map
    rw [← hLaw, Measure.map_map J.measurable_restrict hRead] at hMap
    exact hMap
  · intro t ht
    let i : Icc 0 T := ⟨t, ht⟩
    have hMap := integral_map (μ := finiteSnakeRealLabelKernel hT e)
      hRead.aemeasurable (measurable_pi_apply i).aestronglyMeasurable
    rw [hLaw] at hMap
    exact hMap.symm.trans (integral_eval_finiteSnakeGaussianCoordinateLaw hT e.val e.property.1 i)
  · intro s hs t ht
    let i : Icc 0 T := ⟨s, hs⟩
    let j : Icc 0 T := ⟨t, ht⟩
    have hMap := covariance_map (μ := finiteSnakeRealLabelKernel hT e)
      (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hRead.aemeasurable
    rw [hLaw] at hMap
    exact hMap.symm.trans (covariance_eval_finiteSnakeGaussianCoordinateLaw hT e.val e.property.1 i j)

end WP.V5.Brownian.TangentCoding
