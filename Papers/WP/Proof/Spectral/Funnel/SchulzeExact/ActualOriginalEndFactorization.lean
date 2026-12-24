import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndReferenceGeometry
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndPhysicalRows
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualBandReferenceFactorConstruction
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSignedNestedEndFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedSandwich
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EulerNegativeParameter

/-! Original end localization supplies the same signed nested model
comparison, retained compact band, and measured operators on that band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private abbrev ModelH (s : ℝ≥0) (j : Fin 3) := ActualPDE.L2Space (actualOriginalEndModel s j)
private abbrev OriginalH (s : ℝ≥0) := ActualPDE.L2Space (sourceGroup s)
private abbrev SignedH := Lp ℂ 2 literalPinchingFullArea
private abbrev EndBand (L : ActualOriginalEndCutoffLevels) :=
  Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter)

/-- Exact actual operators kept for the spectral trace and its physical
initial diagonal and pole readouts. -/
structure ActualOriginalEndFactorization (s : ℝ≥0) (j : Fin 3) (V : Set ℍ)
    (J : OrbitSurface (sourceGroup s) → ℝ) (L : ActualOriginalEndCutoffLevels)
    (P : ActualOriginalEndReferenceGeometry s j V J L) (K M : ℂ → EndBand L →L[ℂ] SignedH) where
  bandImage : Set (OrbitSurface (sourceGroup s))
  bandCompact : IsCompact bandImage
  bandPreserving : MeasurePreserving (OrbitSurface.projection (sourceGroup s) ∘ actualOriginalEndPoint s j)
    (literalPinchingBandArea L.kappaInner L.outerOuter) ((OrbitSurface.area (sourceGroup s)).restrict bandImage)
  band : OriginalH s →L[ℂ] EndBand L
  bandContractive : ‖band‖ ≤ 1
  bandAdjointIsometry : Isometry band.adjoint
  bandReadout : ∀ f : OriginalH s, band f =ᵐ[literalPinchingBandArea L.kappaInner L.outerOuter]
    f ∘ OrbitSurface.projection (sourceGroup s) ∘ actualOriginalEndPoint s j
  bandAdjointSupport : ∀ f : EndBand L, ∀ᵐ x ∂OrbitSurface.area (sourceGroup s),
    x ∉ bandImage → band.adjoint f x = 0
  period : ModelH s j →ₗᵢ[ℂ] SignedH
  periodReadout : ∀ f : ModelH s j, period f =ᵐ[literalPinchingFullArea]
    (actualOriginalEndActive s j ×ˢ (univ : Set ℝ)).indicator
      (f ∘ OrbitSurface.projection (actualOriginalEndModel s j) ∘ actualOriginalEndPoint s j)
  outer : OriginalH s →L[ℂ] ModelH s j
  inner : OriginalH s →L[ℂ] ModelH s j
  observe : ModelH s j →L[ℂ] ModelH s j
  observeAdjoint : observe.adjoint = observe
  observeReadout : ∀ f : ModelH s j, observe f =ᵐ[OrbitSurface.area (actualOriginalEndModel s j)]
    fun x => (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J x : ℂ) * f x
  outerReadout : ∀ f : OriginalH s, outer f =ᵐ[OrbitSurface.area (actualOriginalEndModel s j)]
    fun x => (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V P.profiles.outer x : ℂ) *
      f (SubgroupLoops.inclusion _ _ (actual_original_end_model_le s j) x)
  innerReadout : ∀ f : OriginalH s, inner f =ᵐ[OrbitSurface.area (actualOriginalEndModel s j)]
    fun x => (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V P.profiles.kappa x : ℂ) *
      f (SubgroupLoops.inclusion _ _ (actual_original_end_model_le s j) x)
  spectralIdentity : ∀ z ∈ rightHalfPlane (1 / 2),
    IsResolventAt (normalSourceOperator literalNormalSourceFamily s) (z*(1-z)) →
    let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s) (z*(1-z))
    let H := actualOriginalEndModel s j
    let Rₘ := partialResolvent (laplacian H (closedDifferentialGraph_singleValued H)) (z*(1-z))
    let S := observe.comp (outer.comp (R.comp (inner.adjoint.comp observe))) - observe.comp (Rₘ.comp observe)
    period.toContinuousLinearMap.comp (S.comp period.toContinuousLinearMap.adjoint) =
      (K z).comp (band.comp (R.comp (band.adjoint.comp (M (conj z)).adjoint)))

set_option maxHeartbeats 3750000 in
-- One actual model and compact measured band are used by both true graph factors.
/-- Both exact physical Green row families produce the nested comparison
between the genuine original inverse and its own complete cyclic model. -/
theorem exists_actual_original_end_factorization
    (s : ℝ≥0) (j : Fin 3) (V : Set ℍ) (J₀ : OrbitSurface (sourceGroup s) → ℝ)
    (L : ActualOriginalEndCutoffLevels) (P : ActualOriginalEndReferenceGeometry s j V J₀ L)
    (hO : 0 < L.observerInner) (hOL : L.observerInner < L.observerOuter)
    (hLA : L.observerOuter < L.kappaInner) (hAB : L.kappaInner < L.kappaOuter)
    (hBC : L.kappaOuter < L.outerInner) (hCD : L.outerInner < L.outerOuter)
    (hOpening : actualOriginalEndLength s j = 0 → L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1)
    (hW : ∀ r : ℝ, 1 < r → ∃ W : ℝ → ℝ,
      ∀ b ≤ L.observerOuter, ∀ a ∈ Icc L.kappaInner L.outerOuter, ∀ t v : ℝ,
        ‖pinchingSeparatedGreenRow (r : ℂ) (actualOriginalEndLength s j) a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow (r : ℂ) (actualOriginalEndLength s j) a b (t-v)‖ ≤ W b)
    (K M : ℂ → EndBand L →L[ℂ] SignedH)
    (hKA : AnalyticOnNhd ℂ K (rightHalfPlane (1 / 2)))
    (hMA : AnalyticOnNhd ℂ M (rightHalfPlane (1 / 2)))
    (hKR : ∀ z ∈ rightHalfPlane (1 / 2), ∀ f : EndBand L,
      K z f =ᵐ[literalPinchingFullArea] fun x =>
        let κ := actualOriginalEndAreaCutoff j L.outerInner L.outerOuter
        ∫ y, literalPinchingCutoffKernel z (actualOriginalEndLength s j) L.kappaInner L.outerOuter
          L.observerOuter (actualOriginalEndAreaCutoff j L.observerInner L.observerOuter)
          (deriv κ) (deriv (deriv κ)) (x,y) * f y ∂literalPinchingBandArea L.kappaInner L.outerOuter)
    (hMR : ∀ z ∈ rightHalfPlane (1 / 2), ∀ f : EndBand L,
      M z f =ᵐ[literalPinchingFullArea] fun x =>
        let κ := actualOriginalEndAreaCutoff j L.kappaInner L.kappaOuter
        ∫ y, literalPinchingCutoffKernel z (actualOriginalEndLength s j) L.kappaInner L.outerOuter
          L.observerOuter (actualOriginalEndAreaCutoff j L.observerInner L.observerOuter)
          (deriv κ) (deriv (deriv κ)) (x,y) * f y ∂literalPinchingBandArea L.kappaInner L.outerOuter) :
    Nonempty (ActualOriginalEndFactorization s j V J₀ L P K M) := by
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let g := (actualPositiveGreenEndGenerator s j : SL(2, ℝ))
  let gG := literalNormalSourceFamily.graph s
  let gH := closedDifferentialGraph_singleValued H
  let p := actualOriginalEndPoint s j
  let U := actualOriginalEndActive s j
  let a := L.kappaInner
  let b := L.outerOuter
  let c := L.observerOuter
  let ell := actualOriginalEndLength s j
  let μ := literalPinchingFullArea
  let ν := literalPinchingBandArea a b
  have he : 0 ≤ ell := by
    induction j using Fin.lastCases with
    | cast i =>
      rw [show ell = actualOriginalEndLength s i.castSucc from rfl,actualOriginalEndLength,Fin.lastCases_castSucc]
    | last =>
      rw [show ell = actualOriginalEndLength s (Fin.last 2) from rfl,actualOriginalEndLength,Fin.lastCases_last]
      exact s.property
  have hA : 0 < a := hO.trans (hOL.trans hLA)
  have hAB' : a ≤ b := (hAB.trans (hBC.trans hCD)).le
  obtain ⟨B,hBK,hBP,R,hRC,hRI,hRR,hRS⟩ := P.area.exists_band_restriction hHG a b hA hAB'
    V P.openEnd P.saturates P.fibres P.bandInside
  obtain ⟨E,hES,hER,I,hIR,hF,hFR⟩ := P.area.exists_actual_period_isometries
  let F := I.comp E
  let θ := actualCyclicCutoff H G hHG V J₀
  let χ := actualCyclicCutoff H G hHG V P.profiles.outer
  let κ := actualCyclicCutoff H G hHG V P.profiles.kappa
  let j₀ := actualOriginalEndAreaCutoff j L.observerInner L.observerOuter
  let χ₀ := actualOriginalEndAreaCutoff j L.outerInner L.outerOuter
  let κ₀ := actualOriginalEndAreaCutoff j L.kappaInner L.kappaOuter
  have hG₀ : IsResolventAt (laplacian G gG) (-1) := (normalSourceReferenceInverse_spec literalNormalSourceFamily s).2.2.1
  obtain ⟨r,hr,hβ⟩ := negative_test_as_euler_point (0 : ℝ≥0)
  have hr' : (r : ℂ) ∈ rightHalfPlane (1 / 2) := by
    change 1 / 2 < (r : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have hH₀ : IsResolventAt (laplacian H gH) (-1) := by
    have h := actual_cyclic_model_isResolventAt H g rfl gH (r : ℂ) hr'
    rwa [hβ,NNReal.coe_zero,add_zero,Complex.ofReal_one] at h
  obtain ⟨T,N,D,D',C,Q,hQ,hQR,hT,hN,hD,hD',hC,hNested⟩ := exists_actual_nested_end_reference_operators
    H G hHG gG gH hG₀ hH₀ V P.openEnd P.saturates P.fibres χ κ θ P.referenceOuter P.referenceKappa
    P.continuousObserver.measurable P.boundedObserver P.outerOne P.nestedValues
  have hJRead (x : ℝ × ℝ) (hx : x.1 ∈ U) : θ (OrbitSurface.projection H (p x)) = j₀ x.1 :=
    (congrFun (actual_cyclic_cutoff_whole_projection H G hHG V P.saturates J₀) (p x)).trans
      (P.profiles.observerReadout x hx)
  have hCell : ∀ᵐ x ∂μ.restrict (U ×ˢ (univ : Set ℝ)), θ (OrbitSurface.projection H (p x)) = j₀ x.1 :=
    (ae_restrict_mem (P.area.activeMeasurable.prod MeasurableSet.univ)).mono (fun x hx => hJRead x hx.1)
  have hRP := hBP.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hζ := actual_original_end_area_cutoff_profile j L.observerInner L.observerOuter hO hOL
  have hχ := actual_original_end_area_cutoff_profile j L.outerInner L.outerOuter (hA.trans (hAB.trans hBC)) hCD
  have hκ := actual_original_end_area_cutoff_profile j L.kappaInner L.kappaOuter hA hAB
  have hχB : tsupport (deriv χ₀) ⊆ Icc a b := hχ.2.2.2.1.trans
    (Icc_subset_Icc (hAB.trans hBC).le le_rfl)
  have hκB : tsupport (deriv κ₀) ⊆ Icc a b := hκ.2.2.2.1.trans (Icc_subset_Icc le_rfl (hBC.trans hCD).le)
  have hOff (f : ℝ → ℝ) (z : ℂ) (x y : ℝ × ℝ) (hx : x.1 ∉ U) :
      literalPinchingCutoffKernel z ell a b c j₀ (deriv f) (deriv (deriv f)) (x,y) = 0 :=
    actual_original_end_kernel_off_active s j z a b c j₀ (deriv f) (deriv (deriv f)) x y hx
  have hRow (r : ℝ) (_ : 1 < r) := actual_original_end_measured_green_row s j (r : ℂ) a b c hA
  have hPhysical (ψ : OrbitSurface G → ℝ) (γ : ℝ → ℝ) (hγ : ContDiff ℝ 2 γ)
      (hγB : tsupport (deriv γ) ⊆ Icc a b)
      (hγRead : ∀ x : ℝ × ℝ, x.1 ∈ U → actualGreenEndCutoffLift V ψ (p x) = γ x.1) :=
    actual_original_end_physical_commutator s j (fun x => (actualCyclicCutoff H G hHG V ψ x : ℂ))
      γ hγ a b hA hγB (fun x hx => congrArg (fun t : ℝ => (t : ℂ))
        ((congrFun (actual_cyclic_cutoff_whole_projection H G hHG V P.saturates ψ) (p x)).trans (hγRead x hx)))
  have hχ₂ : ContDiff ℝ 2 χ₀ := hχ.1.of_le (by simp)
  have hκ₂ : ContDiff ℝ 2 κ₀ := hκ.1.of_le (by simp)
  have hK := actual_fixed_period_reference_factor_of_original_band H G hHG g rfl gG gH hG₀ V P.openEnd
    P.saturates P.fibres χ P.referenceOuter T D hT hD ell a b c he hA hAB' hLA hOpening P.area
    χ₀ j₀ hχ₂ hχ.2.2.2.2 hχB (fun x hx => hζ.2.2.1 _ hx.le) hW hRow
    θ P.continuousObserver Q hQ hQR hCell E hES hER I hIR R hRR hRP K hKA hKR (hOff χ₀)
    (hPhysical P.profiles.outer χ₀ hχ₂ hχB P.profiles.outerReadout)
  have hM := actual_fixed_period_reference_factor_of_original_band H G hHG g rfl gG gH hG₀ V P.openEnd
    P.saturates P.fibres κ P.referenceKappa N D' hN hD' ell a b c he hA hAB' hLA hOpening P.area
    κ₀ j₀ hκ₂ hκ.2.2.2.2 hκB (fun x hx => hζ.2.2.1 _ hx.le) hW hRow
    θ P.continuousObserver Q hQ hQR hCell E hES hER I hIR R hRR hRP M hMA hMR (hOff κ₀)
    (hPhysical P.profiles.kappa κ₀ hκ₂ hκB P.profiles.kappaReadout)
  have hRecover (Ψ : ℂ → EndBand L →L[ℂ] SignedH) (γ : ℝ → ℝ)
      (hΨ : ∀ z ∈ rightHalfPlane (1 / 2), ∀ f : EndBand L, Ψ z f =ᵐ[μ] fun x =>
        ∫ y, literalPinchingCutoffKernel z ell a b c j₀ (deriv γ) (deriv (deriv γ)) (x,y) * f y ∂ν)
      (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) (f : EndBand L) : F (F.toContinuousLinearMap.adjoint (Ψ z f)) = Ψ z f := by
    apply hFR
    filter_upwards [hΨ z hz f] with x hx ho
    rw [hx]
    have hxU : x.1 ∉ U := fun h => ho ⟨h,mem_univ _⟩
    simp only [hOff γ z x _ hxU,zero_mul,integral_zero]
  refine ⟨⟨B,hBK,hBP,R,hRC,hRI,hRR,hRS,F,hF,T,N,Q,hQ,hQR,hT,hN,?_⟩⟩
  intro z hz hz₀
  have hzc : conj z ∈ rightHalfPlane (1 / 2) := by
    change 1 / 2 < (conj z).re
    rw [Complex.conj_re]
    exact hz
  exact actual_signed_nested_end_factor H G g rfl gG gH hG₀ hH₀ z hz hz₀ T N D D' C Q hQ R F
    (K z) (M (conj z)) (hK z hz) (hM (conj z) hzc) (hRecover K χ₀ hKR z hz)
    (hRecover M κ₀ hMR (conj z) hzc) hC
    (hNested (z*(1-z)) hz₀ (actual_cyclic_model_isResolventAt H g rfl gH z hz))

end WP.V5.Spectral.SchulzeExact
