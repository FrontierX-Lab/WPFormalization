import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourFiniteDistributions
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Fixed-time rerooting preserves the original normalized radial
lifetime law on the actual continuous real-time path space. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private def observeContourTime (x : ℝ) : I :=
  relativeContourTime 0 (projIcc 0 1 zero_le_one x)

private theorem rooted_lifetime_observeContourTime (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (t : I) :
    e (relativeContourTime 0 t : ℝ) = e (t : ℝ) := by
  by_cases h : (t : ℝ) < 1
  · rw [relativeContourTime_zero h]
  · have ht : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h))
    subst t
    change e (Int.fract ((1 : ℝ) - 0)) = e 1
    rw [sub_zero, Int.fract_one, he.1, he.2.1]

private theorem excursionRadialBridge_projIcc (B : Fin 3 → C(ℝ≥0, ℝ)) (x : ℝ) :
    excursionRadialBridge B (projIcc 0 1 zero_le_one x : ℝ) = excursionRadialBridge B x := by
  let t := projIcc 0 1 zero_le_one x
  rw [excursionRadialBridge_apply_of_mem B t.property]
  change _ = ‖(WithLp.toLp 2 (fun i : Fin 3 => B i (t : ℝ).toNNReal - (t : ℝ) * B i 1) :
    EuclideanSpace ℝ (Fin 3))‖
  rfl

private theorem normalizedExcursionRadialBridgeLaw_ae_projIcc (x : ℝ) :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      e (projIcc 0 1 zero_le_one x : ℝ) = e x := by
  have hM : MeasurableSet {e : C(ℝ, ℝ) | e (projIcc 0 1 zero_le_one x : ℝ) = e x} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)
  change ∀ᵐ e ∂Measure.map excursionRadialBridge _, e (projIcc 0 1 zero_le_one x : ℝ) = e x
  exact (ae_map_iff measurable_excursionRadialBridge.aemeasurable hM).mpr
    (ae_of_all _ fun B => excursionRadialBridge_projIcc B x)

private theorem recodeUnitContourLifetime_projIcc (r : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (x : ℝ) :
    recodeUnitContourLifetime r e (projIcc 0 1 zero_le_one x : ℝ) =
      recodeUnitContourLifetime r e x := by
  let t := projIcc 0 1 zero_le_one x
  rw [recodeUnitContourLifetime_apply_mem r t e he, recodeUnitContourLifetime, dite_eq_left he]
  rfl

private theorem normalizedExcursionRadialBridgeLaw_recode_real_finite_evals
    {α : Type*} [Finite α] (r : I) (t : α → ℝ) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e j => recodeUnitContourLifetime r e (t j)) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e j => e (t j)) := by
  let μ := normalizedExcursionRadialBridgeLaw.toMeasure
  let u := observeContourTime ∘ t
  have hBound (j : α) : (u j : ℝ) < 1 := relativeContourTime_lt_one _ _
  have hE : ∀ᵐ e ∂μ, e ∈ rootedUnitContourLifetimes := by
    filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
      ae_holder_normalizedExcursionRadialBridgeLaw] with e he hNon
    exact ⟨he.1, he.2, hNon.1⟩
  have hLeft :
      (fun e j => recodeUnitContourLifetime r e (t j)) =ᵐ[μ]
        (fun e j => recodeUnitContourLifetime r e (u j : ℝ)) := by
    filter_upwards [hE] with e he
    funext j
    exact (recodeUnitContourLifetime_projIcc r e he (t j)).symm.trans
      (rooted_lifetime_observeContourTime (recodeUnitContourLifetime r e)
        (recodeUnitContourLifetime_mem_rooted r e he) (projIcc 0 1 zero_le_one (t j))).symm
  have hAll : ∀ᵐ e ∂μ, ∀ j, e (projIcc 0 1 zero_le_one (t j) : ℝ) = e (t j) :=
    ae_all_iff.mpr fun j => normalizedExcursionRadialBridgeLaw_ae_projIcc (t j)
  have hRight : (fun e j => e (u j : ℝ)) =ᵐ[μ] (fun e j => e (t j)) := by
    filter_upwards [hE, hAll] with e he hall
    funext j
    exact (rooted_lifetime_observeContourTime e he (projIcc 0 1 zero_le_one (t j))).trans (hall j)
  exact (Measure.map_congr hLeft).trans
    ((normalizedExcursionRadialBridgeLaw_recode_finite_evals r u hBound).trans
      (Measure.map_congr hRight))

private theorem continuousRealPath_measure_ext (μ ν : Measure C(ℝ, ℝ)) [IsFiniteMeasure μ]
    (hEval : ∀ s : Finset ℝ, μ.map (fun e (x : s) => e x) = ν.map (fun e (x : s) => e x))
    (hTotal : μ univ = ν univ) : μ = ν := by
  let f (e : C(ℝ, ℝ)) : ℝ → ℝ := e
  have hf : Measurable f := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  have : IsFiniteMeasure (μ.map f) := inferInstance
  have hPush : μ.map f = ν.map f := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : ℝ => ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro U hU
      obtain ⟨s, A, hA, rfl⟩ := (mem_measurableCylinders U).mp hU
      let g (p : ℝ → ℝ) (j : s) := p j
      have hg : Measurable g := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
      change (μ.map f) (g ⁻¹' A) = (ν.map f) (g ⁻¹' A)
      rw [← Measure.map_apply hg hA, ← Measure.map_apply hg hA,
        Measure.map_map hg hf, Measure.map_map hg hf]
      exact congrArg (fun m : Measure (s → ℝ) => m A) (hEval s)
    · simpa only [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ] using hTotal
  have hSpace : (inferInstance : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.comap f (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    calc
      _ = ⨆ x : ℝ, Real.measurableSpace.comap (fun e : C(ℝ, ℝ) => e x) :=
        ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
  ext U hU
  have hU' : MeasurableSet[MeasurableSpace.comap f
      (inferInstance : MeasurableSpace (ℝ → ℝ))] U := hSpace ▸ hU
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU'
  rw [← Measure.map_apply hf hA, ← Measure.map_apply hf hA, hPush]

/-- Fixed-time rerooting preserves the full original normalized radial
lifetime law on the real-time continuous path space. -/
theorem normalizedExcursionRadialBridgeLaw_recode_law (r : I) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map (recodeUnitContourLifetime r) =
      normalizedExcursionRadialBridgeLaw.toMeasure := by
  let μ := normalizedExcursionRadialBridgeLaw.toMeasure
  have hR := measurable_recodeUnitContourLifetime r
  apply continuousRealPath_measure_ext
  · intro s
    have hEval : Measurable (fun e : C(ℝ, ℝ) => fun x : s => e (x : ℝ)) :=
      measurable_pi_iff.mpr fun x => ContinuousMap.measurable_eval (x : ℝ)
    rw [Measure.map_map hEval hR]
    exact normalizedExcursionRadialBridgeLaw_recode_real_finite_evals r (fun x : s => x.val)
  · simp only [Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ]

end WP.V5.Brownian.MeasuredReroot
