import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarRadialFiniteEvaluations
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! The original minimum-rooted ordinary scalar bridge has the full original normalized
radial excursion law on the actual continuous physical unit interval. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)

/-- Restrict the genuine continuous normalized radial lifetime to its physical unit clock. -/
def originalNormalizedRadialUnitPath (e : C(ℝ, ℝ)) : Path :=
  e.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem measurable_originalNormalizedRadialUnitPath :
    Measurable originalNormalizedRadialUnitPath := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact ContinuousMap.measurable_eval (t : ℝ)

private theorem originalUnitPath_measure_ext (μ ν : Measure Path) [IsFiniteMeasure μ]
    (hEval : ∀ s : Finset Time, μ.map (fun e (t : s) => e t) = ν.map (fun e (t : s) => e t))
    (hTotal : μ univ = ν univ) : μ = ν := by
  let f (e : Path) : Time → ℝ := e
  have hf : Measurable f := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have : IsFiniteMeasure (μ.map f) := inferInstance
  have hPush : μ.map f = ν.map f := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : Time => ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro U hU
      obtain ⟨s, A, hA, rfl⟩ := (mem_measurableCylinders U).mp hU
      let g (p : Time → ℝ) (j : s) := p j
      have hg : Measurable g := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : Time)
      change (μ.map f) (g ⁻¹' A) = (ν.map f) (g ⁻¹' A)
      rw [← Measure.map_apply hg hA, ← Measure.map_apply hg hA,
        Measure.map_map hg hf, Measure.map_map hg hf]
      exact congrArg (fun m : Measure (s → ℝ) => m A) (hEval s)
    · simpa only [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ] using hTotal
  have hSpace : (inferInstance : MeasurableSpace Path) =
      MeasurableSpace.comap f (inferInstance : MeasurableSpace (Time → ℝ)) := by
    calc
      _ = ⨆ x : Time, Real.measurableSpace.comap (fun e : Path => e x) :=
        ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
  ext U hU
  have hU' : MeasurableSet[MeasurableSpace.comap f
      (inferInstance : MeasurableSpace (Time → ℝ))] U := hSpace ▸ hU
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU'
  rw [← Measure.map_apply hf hA, ← Measure.map_apply hf hA, hPush]

/-- Vervaat's path identification for the actual original ordinary scalar bridge and
the actual original normalized radial lifetime on their common physical unit clock. -/
theorem originalMinimumRootedScalarUnitPath_law :
    originalUnitScalarPathLaw.map originalMinimumRootedScalarUnitPath =
      normalizedExcursionRadialBridgeLaw.toMeasure.map originalNormalizedRadialUnitPath := by
  let μ := originalUnitScalarPathLaw
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let _ : IsProbabilityMeasure μ := isProbability_originalUnitScalarPathLaw
  have hM := measurable_originalMinimumRootedScalarUnitPath
  have hN := measurable_originalNormalizedRadialUnitPath
  have : IsProbabilityMeasure (μ.map originalMinimumRootedScalarUnitPath) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  apply originalUnitPath_measure_ext
  · intro s
    let E (e : Path) (j : s) := e j.val
    have hE : Measurable E := measurable_pi_iff.mpr fun j => ContinuousMap.measurable_eval j.val
    change (μ.map originalMinimumRootedScalarUnitPath).map E =
      (ν.map originalNormalizedRadialUnitPath).map E
    rw [Measure.map_map hE hM, Measure.map_map hE hN]
    have : IsFiniteMeasure (μ.map (E ∘ originalMinimumRootedScalarUnitPath)) := inferInstance
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    have hf : Measurable (fun x : s → ℝ => (f x : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    rw [lintegral_map hf (hE.comp hM), lintegral_map hf (hE.comp hN)]
    exact originalScalarRadial_finiteEvaluations_lintegral (fun (j : s) => j.val) f
  · rw [Measure.map_apply hM MeasurableSet.univ, Measure.map_apply hN MeasurableSet.univ]
    simp [μ]

end WP.V5.Brownian.MeasuredReroot
