import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualChartTraceMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalContinuousWeightOperator

/-! The same physical Jacobian converts the original weighted Green
diagonal and the weighted pole projection on a compact chart. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane InnerProductSpace ENNReal ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

/-- The actual normalized chart weight pushes to the intended weight
with the genuine hyperbolic area on the projected chart. -/
theorem actual_weighted_physical_square_integral
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ)
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η ψ : ℂ → ℂ) (W : C(Square, ℂ))
    (hW : W =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (g F : ActualPDE.Surface Γ → ℂ) (hg : Measurable g) (hF : Measurable F)
    (hScale : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        ψ z * η z * conj (η z) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g (q z))) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    (∫ t, W t * η (p t) * conj (η (p t)) * F (q (p t)) ∂squareTorusMeasure) =
      ∫ y in q '' physicalHalfOpenSquare c δ, g y * F y ∂ActualPDE.surfaceArea Γ := by
  let S := physicalHalfOpenSquare c δ
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  have hS := measurableSet_physicalHalfOpenSquare c δ hδ
  have hP : Measure.QuasiMeasurePreserving p squareTorusMeasure (volume.restrict S) :=
    ((measurePreserving_affinePhysicalSquare c δ hδ).quasiMeasurePreserving.mono_right
      Measure.smul_absolutelyContinuous).comp
      measurePreserving_compactTorusSquareReadout.quasiMeasurePreserving
  calc
    _ = ∫ t, (((δ ^ 2 / (p t).im ^ 2 : ℝ) : ℂ) * (g (q (p t)) * F (q (p t))))
          ∂squareTorusMeasure := by
        apply integral_congr_ae
        filter_upwards [hP.ae (ae_restrict_mem hS),hW] with t ht hw
        change W t * η (p t) * conj (η (p t)) * F (q (p t)) = _
        change W t = ψ (p t) at hw
        rw [hw,hScale (p t) ht,mul_assoc]
    _ = _ := actual_chart_physical_trace_integral Γ c δ hδ hUpper hInj
      (fun y => g y * F y) (hg.mul hF)

/-- A unit eigenmode observed by the actual weighted chart has its
exact weighted original mass. The formula also holds for every vector. -/
theorem actual_weighted_physical_square_vector_mass
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ)
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η ψ : ℂ → ℂ) (W : C(Square, ℂ))
    (hW : W =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (g : ActualPDE.Surface Γ → ℂ) (hg : Measurable g)
    (hScale : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        ψ z * η z * conj (η z) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g (q z)))
    (U : ActualPDE.L2Space Γ →L[ℂ] SquareL2)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ u : ActualPDE.L2Space Γ, U u =ᵐ[squareTorusMeasure] fun t => η (p t) * u (q (p t)))
    (u : ActualPDE.L2Space Γ) :
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    let X := physicalContinuousWeightOperator squareTorusMeasure W
    inner ℂ (U u) (X (U u)) = ∫ y in q '' physicalHalfOpenSquare c δ,
      g y * (conj (u y) * u y) ∂ActualPDE.surfaceArea Γ := by
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let f (y : ActualPDE.Surface Γ) := conj (u y) * u y
  let X := physicalContinuousWeightOperator squareTorusMeasure W
  have hUm : Measurable (u : ActualPDE.Surface Γ → ℂ) := (Lp.stronglyMeasurable u).measurable
  have hf : Measurable f := (Complex.continuous_conj.measurable.comp hUm).mul hUm
  change inner ℂ (U u) (X (U u)) = ∫ y in q '' physicalHalfOpenSquare c δ,
    g y * f y ∂ActualPDE.surfaceArea Γ
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ t, W t * η (p t) * conj (η (p t)) * f (q (p t)) ∂squareTorusMeasure := by
      apply integral_congr_ae
      filter_upwards [physicalContinuousWeightOperator_readout squareTorusMeasure W (U u),
        hU u] with t ht hu
      change inner ℂ (U u t) (X (U u) t) = _
      rw [ht,hu,RCLike.inner_apply]
      simp only [map_mul,f]
      ring
    _ = _ := actual_weighted_physical_square_integral Γ c δ hδ hUpper hInj η ψ W hW
      g f hg hf hScale

end WP.V5.Spectral.SchulzeExact
