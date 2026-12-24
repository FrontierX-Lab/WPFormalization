import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactCoreAreaContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactPhysicalTraceReadout

/-! The compact core's original area is the finite measured sum of
the identical physical chart weights used in the spectral trace. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal ComplexConjugate BigOperators
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

/-- A genuine finite squared compact partition with the exact physical
chart Jacobian proves joint continuity of its original core area. -/
theorem continuous_actual_original_core_area_of_physical_localizers
    {ι T : Type*} [Fintype ι] [TopologicalSpace T] (s : T → ℝ≥0)
    (core : ∀ t : T, ActualPDE.Surface (sourceGroup (s t)) → ℝ)
    (c : ι → ℂ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hUpper : ∀ i, physicalHalfOpenSquare (c i) (δ i) ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : ∀ i t, InjOn (OrbitSurface.projection (sourceGroup (s t)))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i)))
    (η : ι → ℂ → ℂ) (hη : ∀ i, Continuous (η i)) (hηc : ∀ i, HasCompactSupport (η i))
    (W : ι → T → C(Square, ℂ)) (hW : ∀ i, Continuous (W i)) (ψ : ι → T → ℂ → ℂ)
    (hWψ : ∀ i t, W i t =ᵐ[squareTorusMeasure]
      ψ i t ∘ affinePhysicalSquare (c i) (δ i) ∘ compactTorusSquareReadout)
    (g : ι → ∀ t : T, ActualPDE.Surface (sourceGroup (s t)) → ℂ)
    (hg : ∀ i t, Continuous (g i t)) (hgK : ∀ i t, HasCompactSupport (g i t))
    (hOff : ∀ i t, let q := OrbitSurface.projection (sourceGroup (s t)) ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare (c i) (δ i), g i t x = 0)
    (hScale : ∀ i t, let q := OrbitSurface.projection (sourceGroup (s t)) ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare (c i) (δ i),
        ψ i t z * η i z * conj (η i z) = ((((δ i) ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g i t (q z)))
    (hPart : ∀ t q, (∑ i, g i t q) = ((core t q ^ 2 : ℝ) : ℂ)) :
    Continuous (fun t : T =>
      let Γ := sourceGroup (s t)
      let _ := literalNormalSourceFamily.discrete (s t)
      let _ := literalNormalSourceFamily.free (s t)
      ∫ x in OrbitSurface.fundamentalDomain Γ, (core t (OrbitSurface.projection Γ x)) ^ 2) := by
  apply continuous_actual_core_area_of_finite_physical_weights s core c δ hδ η hη hηc W hW
  intro t
  let Γ := sourceGroup (s t)
  let _ := literalNormalSourceFamily.discrete (s t)
  let _ := literalNormalSourceFamily.free (s t)
  let D := OrbitSurface.fundamentalDomain Γ
  let π := OrbitSurface.projection Γ
  let μ := ActualPDE.surfaceArea Γ
  let ν := (volume : Measure ℍ).restrict D
  let p (i : ι) := affinePhysicalSquare (c i) (δ i) ∘ compactTorusSquareReadout
  have hπ : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have hG (i : ι) : Integrable (fun x => g i t (π x)) ν :=
    hπ.integrable_comp_of_integrable ((hg i t).integrable_of_hasCompactSupport (hgK i t))
  change Complex.ofReal (∫ x, (core t (π x)) ^ 2 ∂ν) =
    ∑ i, ∫ a, W i t a * (η i (p i a) * conj (η i (p i a))) ∂squareTorusMeasure
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ x, ∑ i, g i t (π x) ∂ν := integral_congr_ae (ae_of_all _ (fun x => (hPart t _).symm))
    _ = ∑ i, ∫ x, g i t (π x) ∂ν := integral_finsetSum _ (fun i _ => hG i)
    _ = _ := Finset.sum_congr rfl (fun i _ =>
      (actual_compact_chart_weight_area_fundamental_domain Γ (c i) (δ i) (hδ i)
        (hUpper i) (hInj i t) (η i) (ψ i t) (W i t) (hWψ i t) (g i t) (hg i t).measurable
        (hOff i t) (hScale i t)).symm)

end WP.V5.Spectral.SchulzeExact
