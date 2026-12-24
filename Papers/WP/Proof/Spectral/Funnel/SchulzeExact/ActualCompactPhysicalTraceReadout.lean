import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactChartWeightMass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactRelativeTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalSquareKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWeightedFourierGreenMatrix

/-! The true compact reduced trace used by the analytic construction
has its exact original fundamental-domain value on the real Euler ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology InnerProductSpace ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

local instance compactPhysicalTraceHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem original_fundamental_domain_integral_of_chart_support
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : Set ℂ) (hA : MeasurableSet A) (hUpper : A ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' A))
    (g : ActualPDE.Surface Γ → ℂ) (hg : Measurable g)
    (hOff : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' A, g x = 0) :
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    (∫ x in q '' A, g x ∂ActualPDE.surfaceArea Γ) =
      ∫ y in OrbitSurface.fundamentalDomain Γ, g (OrbitSurface.projection Γ y) := by
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let π := OrbitSurface.projection Γ
  have hQ : ContinuousOn q A := by
    intro z hz
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ∞ω))
        (hUpper hz)).continuousAt).continuousWithinAt
  have hQI : InjOn q A := by
    intro x hx y hy he
    have hx₀ := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hx)
    have hy₀ := UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hy)
    have hxy := hInj (show UpperHalfPlane.ofComplex x ∈ UpperHalfPlane.coe ⁻¹' A by
      rw [hx₀]
      exact hx) (show UpperHalfPlane.ofComplex y ∈ UpperHalfPlane.coe ⁻¹' A by
      rw [hy₀]
      exact hy) he
    simpa only [hx₀,hy₀] using congrArg UpperHalfPlane.coe hxy
  have hImg := hA.image_of_continuousOn_injOn hQ hQI
  have hFD : MeasurePreserving π (volume.restrict (OrbitSurface.fundamentalDomain Γ))
      (ActualPDE.surfaceArea Γ) :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  calc
    _ = ∫ x, g x ∂ActualPDE.surfaceArea Γ := by
      rw [← integral_indicator hImg]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      by_cases hx : x ∈ q '' A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,hOff x hx]
    _ = _ := by
      rw [← hFD.map_eq]
      exact integral_map hFD.measurable.aemeasurable hg.aestronglyMeasurable

/-- The exact original physical weight has its area integral in the
same original fundamental domain as the Green kernel. -/
theorem actual_compact_chart_weight_area_fundamental_domain
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection Γ)
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η ψ : ℂ → ℂ) (W : C(Square, ℂ))
    (hW : W =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (g : ActualPDE.Surface Γ → ℂ) (hg : Measurable g)
    (hOff : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, g x = 0)
    (hScale : let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        ψ z * η z * conj (η z) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g (q z))) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    (∫ t, W t * (η (p t) * conj (η (p t))) ∂squareTorusMeasure) =
      ∫ x in OrbitSurface.fundamentalDomain Γ, g (OrbitSurface.projection Γ x) := by
  have hArea := actual_weighted_physical_square_integral Γ c δ hδ hUpper hInj η ψ W hW
    g (fun _ => (1 : ℂ)) hg measurable_const hScale
  have hFund := original_fundamental_domain_integral_of_chart_support Γ _
    (measurableSet_physicalHalfOpenSquare c δ hδ) hUpper hInj g hg hOff
  simp only [mul_one,mul_assoc] at hArea
  exact hArea.trans hFund

set_option maxHeartbeats 1250000 in
-- The physical quotient, Fourier carrier and moving source are all dependent on the chosen waist.
/-- For one physical chart, the actual reduced Fourier trace gives the
original weighted Green diagonal and the exact same weighted pole mass
on the original fundamental domain. -/
theorem actual_compact_weighted_relative_trace_fundamental_domain
    (T : Set ℝ≥0) (t : T) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1) (d : ℂ)
    (hKernel : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup t)
      (Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
        freeHyperbolicGreenProfile (w : ℂ) y) 0 d))))
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B : ℝ)
    (O : Set ℂ) (hO : IsOpen O) (hOS : O ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hηI : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (V : normalSourceHilbert literalNormalSourceFamily t →L[ℂ] SquareL2)
    (hUV : (U t).comp (normalSourceReferenceInverse literalNormalSourceFamily t) =
      compactChartFourierSmoothing.comp V)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun a => η (p a) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p a))))
    (W : C(Square, ℂ)) (ψ : ℂ → ℂ) (hψ : Continuous ψ)
    (hW : W =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (g : ActualPDE.Surface (sourceGroup t) → ℂ) (hg : Measurable g)
    (hOff : let q := OrbitSurface.projection (sourceGroup t) ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, g x = 0)
    (hScale : let q := OrbitSurface.projection (sourceGroup t) ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        ψ z * η z * conj (η z) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g (q z)))
    (u : normalSourceHilbert literalNormalSourceFamily t)
    (hu : normalSourcePoleProjection literalNormalSourceFamily t = rankOne ℂ u u) :
    let F := literalNormalSourceFamily
    let e := mFourierBasis (d := Fin 2)
    let X := physicalContinuousWeightOperator squareTorusMeasure W
    let L (z : ℂ) := ∑' i, inner ℂ (e i) (X (U t ((normalSourceReducedResolvent F t z -
      normalSourceReferenceInverse F t) ((U t).adjoint (e i)))))
    let k (z : ℂ) := ((modelEnergy t.val.val : ℂ) - z * (1 - z))⁻¹
    let Γ := sourceGroup t
    let _ := literalNormalSourceFamily.discrete t
    let _ := literalNormalSourceFamily.free t
    let D := OrbitSurface.fundamentalDomain Γ
    let π := OrbitSurface.projection Γ
    let P := Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
      freeHyperbolicGreenProfile (w : ℂ) y) 0 d
    let A (p : ActualPDE.Surface Γ) := orbitRegularizedGreenDifferenceKernel Γ P p p
    L (r : ℂ) - L (w : ℂ) =
      (∫ x in D, g (π x) * A (π x)) -
        (k (r : ℂ) - k (w : ℂ)) * ∫ x in D, g (π x) * (conj (u (π x)) * u (π x)) := by
  let Γ := sourceGroup t
  let _ := literalNormalSourceFamily.discrete t
  let _ := literalNormalSourceFamily.free t
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let P := Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
    freeHyperbolicGreenProfile (w : ℂ) y) 0 d
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  let X := physicalContinuousWeightOperator squareTorusMeasure W
  let B₀ (a b : Square) := W a * η (p a) * K (q (p a)) (q (p b)) * conj (η (p b))
  have hKB₀ : Continuous (Function.uncurry B₀) :=
    continuous_actual_weighted_physical_square_kernel Γ c δ hδ hUpper η hη.continuous hηc hηI
      K hKernel W
  have hMat := actual_original_weighted_fourier_green_matrix T t r w hr hw d hKernel c δ hδ B
    O hO hOS hUpper hHeight hInj η hη hηc hηO U hU W ψ hψ hW
  have hTrace := actual_weighted_compact_reduced_reference_difference t.val r w hr hw hwRef
    (U t) V hUV X B₀ hKB₀ hMat u hu
  let f (x : ActualPDE.Surface Γ) := K x x
  let e (x : ActualPDE.Surface Γ) := conj (u x) * u x
  have hf : Measurable f := (hKernel.comp (continuous_id.prodMk continuous_id)).measurable
  have huM : Measurable (u : ActualPDE.Surface Γ → ℂ) := (Lp.stronglyMeasurable u).measurable
  have he : Measurable e := (Complex.continuous_conj.measurable.comp huM).mul huM
  have hArea := actual_weighted_physical_square_integral Γ c δ hδ hUpper (hInj t) η ψ W hW
    g f hg hf hScale
  have hPole := actual_weighted_physical_square_vector_mass Γ c δ hδ hUpper (hInj t) η ψ W hW
    g hg hScale (U t) (hU t) u
  have hDiag : (∫ a, B₀ a a ∂squareTorusMeasure) =
      ∫ a, W a * η (p a) * conj (η (p a)) * f (q (p a)) ∂squareTorusMeasure := by
    apply integral_congr_ae
    apply ae_of_all
    intro a
    change B₀ a a = _
    simp only [B₀,f]
    ring
  have hFD (F₀ : ActualPDE.Surface Γ → ℂ) (hF₀ : Measurable F₀) :
      (∫ x in q '' physicalHalfOpenSquare c δ, g x * F₀ x ∂ActualPDE.surfaceArea Γ) =
        ∫ y in OrbitSurface.fundamentalDomain Γ, g (OrbitSurface.projection Γ y) *
          F₀ (OrbitSurface.projection Γ y) :=
    original_fundamental_domain_integral_of_chart_support Γ _
      (measurableSet_physicalHalfOpenSquare c δ hδ) hUpper (hInj t) (fun x => g x * F₀ x)
      (hg.mul hF₀) (fun x hx => by rw [hOff x hx,zero_mul])
  rw [hDiag,hArea,hPole,hFD f hf,hFD e he] at hTrace
  exact hTrace

end WP.V5.Spectral.SchulzeExact
