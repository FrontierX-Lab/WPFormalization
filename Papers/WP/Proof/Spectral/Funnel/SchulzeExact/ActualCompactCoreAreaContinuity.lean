import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactChartWeightMass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData

/-! Physical compact core area is continuous once its exact finite
chart weights are read in the fixed normalized measured squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal BigOperators
open scoped ComplexConjugate InnerProductSpace
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem fixed_physical_square_bump_in_l2 (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (η : ℂ → ℂ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    MemLp (η ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) 2 squareTorusMeasure := by
  let a := affinePhysicalSquare c δ
  let p := a ∘ compactTorusSquareReadout
  have hp : Measurable p := ((measurePreserving_affinePhysicalSquare c δ hδ).comp
    measurePreserving_compactTorusSquareReadout).measurable
  obtain ⟨M,hM⟩ := (hηc.image hη.norm).bddAbove
  have hB (z : ℂ) : ‖η z‖ ≤ max M 0 := by
    by_cases hz : z ∈ tsupport η
    · exact (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
      exact le_max_right _ _
  exact MemLp.of_bound (hη.measurable.comp hp).aestronglyMeasurable (max M 0)
    (ae_of_all _ (fun t => hB (p t)))

private theorem continuous_original_square_weight_integral {T : Type*} [TopologicalSpace T]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (η : ℂ → ℂ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (W : T → C(Square, ℂ)) (hW : Continuous W) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    Continuous (fun s : T => ∫ t, W s t * (η (p t) * conj (η (p t))) ∂squareTorusMeasure) := by
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let v : SquareL2 := (fixed_physical_square_bump_in_l2 c δ hδ η hη hηc).toLp (η ∘ p)
  let X (s : T) := physicalContinuousWeightOperator squareTorusMeasure (W s)
  have hX : Continuous X := (physicalContinuousWeightOperator squareTorusMeasure).continuous.comp hW
  have hXv : Continuous (fun s => X s v) := hX.clm_apply continuous_const
  apply ((continuous_const (y := v)).inner hXv).congr
  intro s
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalContinuousWeightOperator_readout squareTorusMeasure (W s) v,
    (fixed_physical_square_bump_in_l2 c δ hδ η hη hηc).coeFn_toLp] with t hXt hVt
  change inner ℂ (v t) (X s v t) = _
  change v t = η (p t) at hVt
  rw [hXt,hVt,RCLike.inner_apply]
  ring

/-- The exact finite chart formula for the genuine core area inherits
continuity from the same moving multiplication weights as the traces. -/
theorem continuous_actual_core_area_of_finite_physical_weights
    {ι T : Type*} [Fintype ι] [TopologicalSpace T] (s : T → ℝ≥0)
    (core : ∀ t : T, ActualPDE.Surface (sourceGroup (s t)) → ℝ)
    (c : ι → ℂ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (η : ι → ℂ → ℂ) (hη : ∀ i, Continuous (η i)) (hηc : ∀ i, HasCompactSupport (η i))
    (W : ι → T → C(Square, ℂ)) (hW : ∀ i, Continuous (W i))
    (hArea : ∀ t : T,
      let Γ := sourceGroup (s t)
      let _ := literalNormalSourceFamily.discrete (s t)
      let _ := literalNormalSourceFamily.free (s t)
      let p (i : ι) := affinePhysicalSquare (c i) (δ i) ∘ compactTorusSquareReadout
      Complex.ofReal (∫ x in OrbitSurface.fundamentalDomain Γ,
        (core t (OrbitSurface.projection Γ x)) ^ 2) =
        ∑ i, ∫ a, W i t a * (η i (p i a) * conj (η i (p i a))) ∂squareTorusMeasure) :
    Continuous (fun t : T =>
      let Γ := sourceGroup (s t)
      let _ := literalNormalSourceFamily.discrete (s t)
      let _ := literalNormalSourceFamily.free (s t)
      ∫ x in OrbitSurface.fundamentalDomain Γ, (core t (OrbitSurface.projection Γ x)) ^ 2) := by
  let p (i : ι) := affinePhysicalSquare (c i) (δ i) ∘ compactTorusSquareReadout
  have hSum : Continuous (fun t : T =>
      ∑ i, ∫ a, W i t a * (η i (p i a) * conj (η i (p i a))) ∂squareTorusMeasure) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_original_square_weight_integral (c i) (δ i) (hδ i) (η i) (hη i) (hηc i)
        (W i) (hW i))
  apply (Complex.continuous_re.comp hSum).congr
  intro t
  simpa only [p,Complex.ofReal_re,Function.comp_apply] using
    (congrArg Complex.re (hArea t)).symm

end WP.V5.Spectral.SchulzeExact
