import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeContinuousLaw
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The Borel conditional Gaussian law on the original two-sided plane
label paths, with the exact lifetime covariance on exterior intervals. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

/-- The lifetime regularity needed for the continuous Gaussian realization. -/
abbrev PlaneSnakeHolderLifetime := {X : C(ℝ, ℝ) // (∀ t, 0 ≤ X t) ∧ X 0 = 0 ∧
  ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X (Icc (-((n : ℝ) + 1)) (n + 1))}

private theorem isClosed_planeCovariance_lowerBound (s t a : ℝ) :
    IsClosed {X : PlaneSnakeHolderLifetime | a ≤ planeLifetimeCovariance X.val s t} := by
  have hEq : {X : PlaneSnakeHolderLifetime | a ≤ planeLifetimeCovariance X.val s t} =
      ⋂ u : planeLifetimeInterval s t, {X : PlaneSnakeHolderLifetime | a ≤ X.val u} := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter]
    change a ≤ sInf (X.val '' planeLifetimeInterval s t) ↔ ∀ u : planeLifetimeInterval s t, a ≤ X.val u
    have hBelow : BddBelow (X.val '' planeLifetimeInterval s t) :=
      ⟨0, by rintro _ ⟨u, _, rfl⟩; exact X.property.1 u⟩
    have hMem : s ∈ planeLifetimeInterval s t := by
      rw [planeLifetimeInterval]
      split
      · exact left_mem_uIcc
      · rcases le_total s t with h | h
        · exact Or.inl (by rw [min_eq_left h]; exact self_mem_Iic)
        · exact Or.inr (by rw [max_eq_left h]; exact self_mem_Ici)
    constructor
    · intro h u
      exact h.trans (csInf_le hBelow ⟨u.val, u.property, rfl⟩)
    · intro h
      refine le_csInf ⟨X.val s, s, hMem, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact h ⟨u, hu⟩
  rw [hEq]
  exact isClosed_iInter fun u => isClosed_le continuous_const (by fun_prop)

theorem measurable_planeLifetimeCovariance (s t : ℝ) :
    Measurable (fun X : PlaneSnakeHolderLifetime => planeLifetimeCovariance X.val s t) := by
  apply measurable_of_Iio
  intro a
  have h := (isClosed_planeCovariance_lowerBound s t a).measurableSet.compl
  change MeasurableSet {X : PlaneSnakeHolderLifetime | planeLifetimeCovariance X.val s t < a}
  simpa only [Set.compl_ofPred, not_le] using h

private theorem measurable_planeSnakeGaussianFamily (J : Finset ℝ) :
    Measurable (fun X : PlaneSnakeHolderLifetime => planeSnakeGaussianFamily X.val J) := by
  have hCov : Measurable (fun X : PlaneSnakeHolderLifetime => planeSnakeCovariance X.val J) := by
    refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun t => ?_
    exact measurable_planeLifetimeCovariance s t
  let read := (MeasurableEquiv.toLp 2 (J → ℝ)).symm
  exact (Measure.measurable_map read read.measurable).comp
    (measurable_multivariateGaussian.comp (measurable_const.prodMk hCov))

private def planeSnakeContinuousPathLaw (X : PlaneSnakeHolderLifetime) :
    ProbabilityMeasure C(ℝ, ℝ) :=
  (exists_continuous_planeSnakeGaussianLaw X.val X.property.1 X.property.2.1 X.property.2.2).choose

private theorem planeSnakeContinuousPathLaw_restrict (X : PlaneSnakeHolderLifetime) (J : Finset ℝ) :
    HasLaw (fun (Z : C(ℝ, ℝ)) => J.restrict Z) (planeSnakeGaussianFamily X.val J)
      (planeSnakeContinuousPathLaw X).toMeasure :=
  (exists_continuous_planeSnakeGaussianLaw X.val X.property.1 X.property.2.1 X.property.2.2).choose_spec J

private theorem measurable_planeSnakeCoordinateLaw :
    Measurable (fun X : PlaneSnakeHolderLifetime =>
      (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hEval (X : PlaneSnakeHolderLifetime) :
      (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure (cylinder J U) =
        planeSnakeGaussianFamily X.val J U :=
    (show IsProjectiveLimit (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure
      (planeSnakeGaussianFamily X.val) from
      fun I => (planeSnakeGaussianCoordinateLaw_restrict X.val X.property.1 X.property.2.1 I).map_eq).measure_cylinder J hU
  simp only [hEval]
  exact (Measure.measurable_coe hU).comp (measurable_planeSnakeGaussianFamily J)

private theorem planeSnakeContinuousPathLaw_coordinates (X : PlaneSnakeHolderLifetime) :
    (planeSnakeContinuousPathLaw X).toMeasure.map (fun Z : C(ℝ, ℝ) => (Z : ℝ → ℝ)) =
      (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure := by
  let read (Z : C(ℝ, ℝ)) : ℝ → ℝ := Z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hContinuous : IsProjectiveLimit ((planeSnakeContinuousPathLaw X).toMeasure.map read)
      (planeSnakeGaussianFamily X.val) := by
    intro J
    rw [Measure.map_map J.measurable_restrict hRead]
    exact (planeSnakeContinuousPathLaw_restrict X J).map_eq
  exact hContinuous.unique fun J => (planeSnakeGaussianCoordinateLaw_restrict X.val X.property.1 X.property.2.1 J).map_eq

private theorem measurable_planeSnakeContinuousPathLaw :
    Measurable (fun X : PlaneSnakeHolderLifetime => (planeSnakeContinuousPathLaw X).toMeasure) := by
  let read (Z : C(ℝ, ℝ)) : ℝ → ℝ := Z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hSpace : (inferInstance : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.comap read (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    calc
      _ = ⨆ t : ℝ, (inferInstance : MeasurableSpace ℝ).comap
          (fun Z : C(ℝ, ℝ) => Z t) := ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        change _ = (⨆ t : ℝ, (inferInstance : MeasurableSpace ℝ).comap (fun z : ℝ → ℝ => z t)).comap read
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, read]
  refine Measure.measurable_measure.mpr fun S hS => ?_
  have hS' : MeasurableSet[MeasurableSpace.comap read inferInstance] S := hSpace ▸ hS
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  have hEval (X : PlaneSnakeHolderLifetime) :
      (planeSnakeContinuousPathLaw X).toMeasure (read ⁻¹' U) =
        (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure U := by
    rw [← Measure.map_apply hRead hU, planeSnakeContinuousPathLaw_coordinates]
  simp only [hEval]
  exact (Measure.measurable_coe hU).comp measurable_planeSnakeCoordinateLaw

/-- The actual continuous plane label kernel given the original lifetime. -/
def planeSnakeLabelKernel : Kernel PlaneSnakeHolderLifetime C(ℝ, ℝ) where
  toFun X := (planeSnakeContinuousPathLaw X).toMeasure
  measurable' := measurable_planeSnakeContinuousPathLaw

instance planeSnakeLabelKernel_isMarkov : IsMarkovKernel planeSnakeLabelKernel :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (planeSnakeContinuousPathLaw _).toMeasure)⟩

theorem planeSnakeLabelKernel_restrict (X : PlaneSnakeHolderLifetime) (J : Finset ℝ) :
    HasLaw (fun (Z : C(ℝ, ℝ)) => J.restrict Z) (planeSnakeGaussianFamily X.val J) (planeSnakeLabelKernel X) :=
  planeSnakeContinuousPathLaw_restrict X J

theorem planeSnakeLabelKernel_moments (X : PlaneSnakeHolderLifetime) :
    IsGaussianProcess (fun (t : ℝ) (Z : C(ℝ, ℝ)) => Z t) (planeSnakeLabelKernel X) ∧
    (∀ t : ℝ, (∫ Z, Z t ∂(planeSnakeLabelKernel X)) = 0) ∧
    ∀ s t : ℝ, cov[fun Z => Z s, fun Z => Z t; planeSnakeLabelKernel X] = planeLifetimeCovariance X.val s t := by
  let read (Z : C(ℝ, ℝ)) : ℝ → ℝ := Z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have hLaw : (planeSnakeLabelKernel X).map read =
      (planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1).toMeasure :=
    planeSnakeContinuousPathLaw_coordinates X
  let hGaussian := isGaussianProcess_planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1
  refine ⟨⟨fun J => ?_⟩, ?_, ?_⟩
  · refine ⟨(J.measurable_restrict.comp hRead).aemeasurable, ?_⟩
    have hMap := (hGaussian.hasGaussianLaw J).isGaussian_map
    rw [← hLaw, Measure.map_map J.measurable_restrict hRead] at hMap
    exact hMap
  · intro t
    have hMap := integral_map (μ := planeSnakeLabelKernel X)
      hRead.aemeasurable (measurable_pi_apply t).aestronglyMeasurable
    rw [hLaw] at hMap
    exact hMap.symm.trans (integral_eval_planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1 t)
  · intro s t
    have hMap := covariance_map (μ := planeSnakeLabelKernel X)
      (measurable_pi_apply s).aestronglyMeasurable (measurable_pi_apply t).aestronglyMeasurable hRead.aemeasurable
    rw [hLaw] at hMap
    exact hMap.symm.trans (covariance_eval_planeSnakeGaussianCoordinateLaw X.val X.property.1 X.property.2.1 s t)

end WP.V5.Brownian.TangentCoding
