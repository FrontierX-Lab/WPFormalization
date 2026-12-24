import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLocalizedReducedTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalChartFourierProfiles
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingReducedResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EulerNegativeParameter

/-! The actual original reduced Fourier diagonal uses genuine adjoint
test profiles on the very same physical normalized chart. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory UnitAddTorus InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta

local instance actualNormalFourierTraceHaarMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem compact_original_chart_profile_negative_coefficients
    (T : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K) (f : ℍ → ℂ) (hf : Continuous f)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s)) K)
    (u : ∀ s : T, NormalCompactGreenTest s K f) (r : ℝ) (hr : 1 < r) :
    Continuous (fun s : T => inner ℂ ((u s).memLp.toLp (u s).value)
        (partialResolvent (normalSourceOperator literalNormalSourceFamily s)
          ((r : ℂ) * (1-(r : ℂ))) ((u s).memLp.toLp (u s).value))) := by
  have hGreen := continuous_actual_normal_negative_green_compact_matrix T r hr
    K K hK hK f f hf hf hInj hInj u u
  apply hGreen.congr
  intro s
  have he : (r : ℂ) * (1-(r : ℂ)) = -((r*(r-1) : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  exact congrArg (fun V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ]
    normalSourceHilbert literalNormalSourceFamily s => inner ℂ ((u s).memLp.toLp (u s).value)
      (V ((u s).memLp.toLp (u s).value))) (literal_source_spherical_green_eq_partialResolvent s r hr)

/-- Along any one fixed physical chart profile the exact original pole-free
diagonal, with the anchor inverse removed, varies jointly at zero waist. -/
theorem continuous_actual_normal_compact_reduced_diagonal
    (T : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K) (f : ℍ → ℂ) (hf : Continuous f)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s)) K)
    (u : ∀ s : T, NormalCompactGreenTest s K f) :
    Continuous (fun p : T × RightSpectralParameter =>
      inner ℂ ((u p.1).memLp.toLp (u p.1).value)
        ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((u p.1).memLp.toLp (u p.1).value))) := by
  let x (s : T) : normalSourceHilbert literalNormalSourceFamily s := (u s).memLp.toLp (u s).value
  let c : ℂ := ∫ y in K, inner ℂ (f y) (f y)
  have hEq (s : T) : inner ℂ (x s) (x s) = c := normal_compact_green_test_inner hK (hInj s) (u s) (u s)
  have hNorm (s : T) : ‖x s‖ * ‖x s‖ ≤ c.re := by
    rw [← pow_two,← inner_self_eq_norm_sq (𝕜 := ℂ) (x s),hEq]
    exact le_rfl
  have hPair : Continuous (fun s : T => inner ℂ (x s) (x s)) :=
    continuous_const.congr (fun s => (hEq s).symm)
  have hNeg := compact_original_chart_profile_negative_coefficients T K hK f hf hInj u
  have hQ := continuous_actual_normal_reduced_resolvent_coefficient literalNormalSourceFamily
    Subtype.val continuous_subtype_val x x c.re hNorm hPair hNeg
  obtain ⟨r,hr,he⟩ := negative_test_as_euler_point 0
  have hS : Continuous (fun s : T => inner ℂ (x s)
      (normalSourceReferenceInverse literalNormalSourceFamily s (x s))) := by
    simpa only [he,normalSourceReferenceInverse,NNReal.coe_zero,add_zero,Complex.ofReal_one] using
      hNeg r hr
  apply (hQ.sub (hS.comp continuous_fst)).congr
  intro p
  let Q := normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val
  let S := normalSourceReferenceInverse literalNormalSourceFamily p.1
  change inner ℂ (x p.1) (Q (x p.1)) - inner ℂ (x p.1) (S (x p.1)) =
    inner ℂ (x p.1) ((Q-S) (x p.1))
  rw [sub_apply,inner_sub_right]

/-- The genuine Fourier observation operators of a fixed physical chart
have jointly continuous localized traces of the actual reduced inverse. -/
theorem continuousOn_actual_normal_reduced_fourier_chart_trace
    (T : Set ℝ≥0) (c : ℂ) (δ B : ℝ) (hδ : 0 < δ)
    (W : Set ℂ) (hW : IsOpen W) (hWS : W ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ x ∈ physicalHalfOpenSquare c δ, x.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun t => η (p t) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p t))))
    (D : Set (T × RightSpectralParameter)) (B₀ C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ p ∈ D, ‖normalSourceReducedMiddle literalNormalSourceFamily p.1 p.2.val‖ ≤ C)
    (hFactor : ∀ s : T, ∃ V : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2,
      ‖V‖ ≤ B₀ ∧ (U s).comp (normalSourceReferenceInverse literalNormalSourceFamily s) =
        compactChartFourierSmoothing.comp V) :
    ContinuousOn (fun p : T × RightSpectralParameter => ∑' j : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (U p.1 ((normalSourceReducedResolvent literalNormalSourceFamily p.1 p.2.val -
          normalSourceReferenceInverse literalNormalSourceFamily p.1)
          ((U p.1).adjoint ((mFourierBasis (d := Fin 2)) j))))) D := by
  let F := literalNormalSourceFamily
  let e := mFourierBasis (d := Fin 2)
  have hDiag (j : Fin 2 → ℤ) : Continuous (fun p : T × RightSpectralParameter => inner ℂ (e j)
      (U p.1 ((normalSourceReducedResolvent F p.1 p.2.val - normalSourceReferenceInverse F p.1)
        ((U p.1).adjoint (e j))))) := by
    let ψ := affinePhysicalFourierProfile c δ j
    obtain ⟨K,f,hK,hf,hKI,u,hRead⟩ := exists_actual_normal_chart_adjoint_compact_profile
      T c δ hδ B W hW hWS hUpper hHeight hInj η ψ hη
      (contDiff_affinePhysicalFourierProfile c δ j) hηc hηW U (e j) hU
      (squareFourierBasis_ae_affinePhysicalProfile c δ hδ j)
    apply (continuous_actual_normal_compact_reduced_diagonal T K hK f hf hKI u).congr
    intro p
    have he := (U p.1).adjoint_inner_left
      ((normalSourceReducedResolvent F p.1 p.2.val - normalSourceReferenceInverse F p.1)
        ((U p.1).adjoint (e j))) (e j)
    simpa only [hRead p.1,F] using he
  exact actual_normal_reduced_chart_trace_continuousOn F
    (fun p : T × RightSpectralParameter => (p.1 : ℝ≥0)) (fun p => p.2.val) D (fun p => U p.1)
    (fun p _ => p.2.property) B₀ C hC hM (fun p => hFactor p.1) (fun j => (hDiag j).continuousOn)

end WP.V5.Spectral.SchulzeExact
