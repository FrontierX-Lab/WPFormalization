import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndFactorReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalBandCompactTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndFixedPeriodIntegral
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndAnalyticBandReadout

/-! The actual first real spectral traces of the moving signed band
integrate to the unchanged original fundamental-domain end term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The actual localized original observation on the fixed signed plane. -/
def ActualOriginalEndFactorization.observation
    {s : ℝ≥0} {j : Fin 3} {V : Set ℍ} {J : OrbitSurface (sourceGroup s) → ℝ}
    {L : ActualOriginalEndCutoffLevels} {P : ActualOriginalEndReferenceGeometry s j V J L}
    {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ] Lp ℂ 2 literalPinchingFullArea}
    (A : ActualOriginalEndFactorization s j V J L P K M) :
    normalSourceHilbert literalNormalSourceFamily s →L[ℂ] Lp ℂ 2 literalPinchingFullArea :=
  A.period.toContinuousLinearMap.comp (A.observe.comp A.outer)

/-- Compression of the genuine complete cyclic resolvent to the same
fixed signed plane and its actual observer. -/
def ActualOriginalEndFactorization.modelComparison
    {s : ℝ≥0} {j : Fin 3} {V : Set ℍ} {J : OrbitSurface (sourceGroup s) → ℝ}
    {L : ActualOriginalEndCutoffLevels} {P : ActualOriginalEndReferenceGeometry s j V J L}
    {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ] Lp ℂ 2 literalPinchingFullArea}
    (A : ActualOriginalEndFactorization s j V J L P K M) (z : ℂ) :
    Lp ℂ 2 literalPinchingFullArea →L[ℂ] Lp ℂ 2 literalPinchingFullArea :=
  let H := actualOriginalEndModel s j
  let S := partialResolvent (laplacian H (closedDifferentialGraph_singleValued H)) (z*(1-z))
  A.period.toContinuousLinearMap.comp (A.observe.comp (S.comp
    (A.observe.comp A.period.toContinuousLinearMap.adjoint)))

/-- The two chosen auxiliary maps give the identical original
observation, so the initial and analytic comparisons agree exactly. -/
theorem ActualOriginalEndFactorization.comparison_eq_physical
    {s : ℝ≥0} {j : Fin 3} {V : Set ℍ} {J : OrbitSurface (sourceGroup s) → ℝ}
    {L : ActualOriginalEndCutoffLevels} {P : ActualOriginalEndReferenceGeometry s j V J L}
    {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ] Lp ℂ 2 literalPinchingFullArea}
    (A : ActualOriginalEndFactorization s j V J L P K M) (z : ℂ) :
    A.comparison z = actualEndPhysicalRelativeOperator s A.observation (A.modelComparison z) z := by
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let θ := actualCyclicCutoff H G hHG V J
  let χ := actualCyclicCutoff H G hHG V P.profiles.outer
  let κ := actualCyclicCutoff H G hHG V P.profiles.kappa
  obtain ⟨hχ,hκ⟩ := actual_original_end_observer_products P
  obtain ⟨_,hEq⟩ := actual_nested_end_observer_readouts H G hHG θ χ κ hχ hκ A.observe A.outer A.inner
    A.observeReadout A.outerReadout A.innerReadout
  have h := congrArg ContinuousLinearMap.adjoint hEq
  change (A.observe.comp A.inner).adjoint = (A.observe.comp A.outer).adjoint at h
  rw [adjoint_comp,adjoint_comp,A.observeAdjoint] at h
  apply ContinuousLinearMap.ext
  intro f
  simp only [ActualOriginalEndFactorization.comparison,actualEndPhysicalRelativeOperator,
    ActualOriginalEndFactorization.observation,ActualOriginalEndFactorization.modelComparison,
    adjoint_comp,A.observeAdjoint,comp_apply,sub_apply,map_sub]
  rw [show A.inner.adjoint (A.observe (A.period.toContinuousLinearMap.adjoint f)) =
    A.outer.adjoint (A.observe (A.period.toContinuousLinearMap.adjoint f)) from
      congrArg (fun Q : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G =>
        Q (A.period.toContinuousLinearMap.adjoint f)) h]

/-- The same original complete cyclic resolvent comparison is analytic
at every right-half-plane point, including the original low pole. -/
theorem ActualOriginalEndFactorization.analytic_modelComparison
    {s : ℝ≥0} {j : Fin 3} {V : Set ℍ} {J : OrbitSurface (sourceGroup s) → ℝ}
    {L : ActualOriginalEndCutoffLevels} {P : ActualOriginalEndReferenceGeometry s j V J L}
    {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ] Lp ℂ 2 literalPinchingFullArea}
    (A : ActualOriginalEndFactorization s j V J L P K M) :
    AnalyticOnNhd ℂ A.modelComparison (rightHalfPlane (1 / 2)) := by
  let H := actualOriginalEndModel s j
  let E := A.period.toContinuousLinearMap.comp A.observe
  let F := A.observe.comp A.period.toContinuousLinearMap.adjoint
  let Y := Lp ℂ 2 literalPinchingFullArea
  let D : (ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) →L[ℂ] (Y →L[ℂ] Y) :=
    (ContinuousLinearMap.compL ℂ Y (ActualPDE.L2Space H) Y E).comp
      ((ContinuousLinearMap.compL ℂ Y (ActualPDE.L2Space H) (ActualPDE.L2Space H)).flip F)
  have hS := actual_cyclic_model_resolvent_analyticOnNhd H
    (actualPositiveGreenEndGenerator s j : SL(2, ℝ)) rfl (closedDifferentialGraph_singleValued H)
  intro z hz
  exact (D.analyticAt _).comp (hS z hz)

private theorem actual_initial_period_resolvent (s : ℝ≥0) (r : ℝ) (hr : 1 < r) :
    IsResolventAt (normalSourceOperator literalNormalSourceFamily s) ((r : ℂ)*(1-(r : ℂ))) := by
  let A := normalSourceOperator literalNormalSourceFamily s
  have hR : r*(1-r) < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans hr) (sub_neg.mpr hr)
  have hG := ActualOperator.laplacian_nonnegative (sourceGroup s) (literalNormalSourceFamily.graph s)
  have hS := ActualOperator.laplacian_selfAdjoint (sourceGroup s) (literalNormalSourceFamily.graph s)
  have hC := ActualOperator.laplacian_isClosed (sourceGroup s) (literalNormalSourceFamily.graph s)
  have h := WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_realSpectrum_subset A hS hC hG
  have hNot : r * (1-r) ∉ realSpectrum A := fun hx => hR.not_ge (h hx)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul]
  exact not_not.mp hNot

set_option maxHeartbeats 2000000 in
-- Trace class is supplied by the actual Hilbert rows, and the local cell formula is exact on the original period.
/-- The exact signed diagonal on all three original kinds of end has
its original FD integral as the fixed-period signed operator trace. -/
theorem ActualOriginalEndFactorization.initial_trace
    {s : ℝ≥0} {j : Fin 3} {a b e m a₁ b₁ a₂ b₂ : ℝ}
    (W : ActualCompleteGreenWindowSlice s a b e m a₁ b₁ a₂ b₂)
    {L : ActualOriginalEndCutoffLevels}
    {P : ActualOriginalEndReferenceGeometry s j (actualPositiveGreenEndRegion s W.markedRegion j)
      (W.ends j) L}
    {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ] Lp ℂ 2 literalPinchingFullArea}
    (A : ActualOriginalEndFactorization s j _ _ L P K M)
    {I N : Type*} [Countable I]
    (e₀ : HilbertBasis I ℂ (Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter)))
    (b₀ : HilbertBasis N ℂ (Lp ℂ 2 literalPinchingFullArea)) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (hK : ∀ x ∈ ({r,w} : Set ℝ), Summable fun i => ‖(K (x : ℂ)).adjoint (b₀ i)‖ ^ 2)
    (hM : ∀ x ∈ ({r,w} : Set ℝ), Summable fun i => ‖(M (x : ℂ)).adjoint (b₀ i)‖ ^ 2)
    (hOff : ∀ x ∈ ({r,w} : Set ℝ), ∀ f : Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter),
      ∀ᵐ y ∂literalPinchingFullArea, y.1 ∉ actualOriginalEndActive s j → K (x : ℂ) f y = 0) :
    let G := actualWindowEndInitialIntegrand s a b e m a₁ b₁ a₂ b₂ W j r w
    let D := OrbitSurface.fundamentalDomain (sourceGroup s)
    IntegrableOn G D ∧ HasSum (fun i => Inner.inner ℂ (b₀ i)
      ((A.comparison (r : ℂ) - A.comparison (w : ℂ)) (b₀ i))) (∫ x in D,G x) := by
  intro F D
  let μ := literalPinchingFullArea
  let ν := literalPinchingBandArea L.kappaInner L.outerOuter
  let U := actualOriginalEndActive s j ×ˢ (univ : Set ℝ)
  let V := actualPositiveGreenEndRegion s W.markedRegion j
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let p := OrbitSurface.projection H ∘ actualOriginalEndPoint s j
  let e := SubgroupLoops.inclusion H G hHG
  let θ := actualCyclicCutoff H G hHG V (W.ends j)
  let P₀ := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
  let R := actualOriginalEndSignedKernel s j V (W.ends j) r w
  let R₀ (x y : OrbitSurface H) := (θ x : ℂ) *
    (orbitRegularizedGreenDifferenceKernel G P₀ (e x) (e y) -
      orbitRegularizedGreenDifferenceKernel H P₀ x y) * (θ y : ℂ)
  let : IsFiniteMeasureOnCompacts μ := by
    unfold μ literalPinchingFullArea
    infer_instance
  have hUM : MeasurableSet U := P.area.activeMeasurable.prod MeasurableSet.univ
  have hUO : IsOpen U := by
    have hOpen : IsOpen (actualOriginalEndActive s j) := by
      induction j using Fin.lastCases with
      | cast i => rw [actualOriginalEndActive,Fin.lastCases_castSucc]; exact isOpen_Ioi
      | last => rw [actualOriginalEndActive,Fin.lastCases_last]; split; exact isOpen_Ioi; exact isOpen_univ
    exact hOpen.prod isOpen_univ
  let : LocallyCompactSpace U := hUO.locallyCompactSpace
  have hUS : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hpC : ContinuousOn p U := (OrbitSurface.continuous_projection H).comp_continuousOn P.area.chartContinuous
  have hK₀ := continuous_actual_abel_green_kernel_of_original_group G r w hr hw
  have hM₀ := continuous_actual_abel_green_kernel_of_original_group H r w hr hw
  have hR₀ : Continuous (Function.uncurry R₀) := by
    have hθ := Complex.continuous_ofReal.comp P.continuousObserver
    exact ((hθ.comp continuous_fst).mul
      ((hK₀.comp ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))).sub hM₀)).mul
        (hθ.comp continuous_snd)
  have hRC : ContinuousOn (Function.uncurry R) (U ×ˢ U) := by
    apply (hR₀.comp_continuousOn ((hpC.comp continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk
      (hpC.comp continuous_snd.continuousOn (fun _ hx => hx.2)))).congr
    intro x hx
    change R x.1 x.2 = R₀ (p x.1) (p x.2)
    have hx₁ : x.1 ∈ actualOriginalEndActive s j ×ˢ (univ : Set ℝ) := hx.1
    have hx₂ : x.2 ∈ actualOriginalEndActive s j ×ˢ (univ : Set ℝ) := hx.2
    simp only [R,actualOriginalEndSignedKernel,indicator_of_mem hx₁,indicator_of_mem hx₂]
    rfl
  have hROff : ∀ᵐ x ∂μ, x ∉ U → R x x = 0 := Eventually.of_forall fun x hx => by
    have hx' : x ∉ actualOriginalEndActive s j ×ˢ (univ : Set ℝ) := hx
    simp only [R,actualOriginalEndSignedKernel,indicator_of_notMem hx']
  let point (t : Bool) := if t then r else w
  have hpoint (t : Bool) : point t ∈ ({r,w} : Set ℝ) := by cases t <;> simp [point]
  have hp01 (t : Bool) : 1 < point t := by cases t <;> simp [point,hr,hw]
  let X (t : Bool) := K (point t : ℂ)
  let Y (t : Bool) := M (point t : ℂ)
  let Z (t : Bool) := A.band.comp ((partialResolvent (normalSourceOperator literalNormalSourceFamily s)
    ((point t : ℂ)*(1-(point t : ℂ)))).comp A.band.adjoint)
  have hBand (t : Bool) : A.comparison (point t : ℂ) = (X t).comp ((Z t).comp (Y t).adjoint) := by
    have ht := hp01 t
    have hRight : (point t : ℂ) ∈ rightHalfPlane (1/2) := by
      change 1 / 2 < (point t : ℂ).re
      rw [Complex.ofReal_re]
      linarith
    have h := A.spectralIdentity (point t : ℂ) hRight (actual_initial_period_resolvent s (point t) ht)
    simpa only [ActualOriginalEndFactorization.comparison,X,Y,Z,Complex.conj_ofReal,comp_assoc] using h
  have hXOff (t : Bool) (v : Lp ℂ 2 ν) : ∀ᵐ x ∂μ, x ∉ U → X t v x = 0 := by
    filter_upwards [hOff _ (hpoint t) v] with x hx h
    exact hx (fun hn => h ⟨hn,mem_univ _⟩)
  have hCell (D₀ : Set (ℝ × ℝ)) (hD₀ : IsCompact D₀) (hDU : D₀ ⊆ U)
      (O : Set (ℝ × ℝ)) (hO : MeasurableSet O) (hμO : μ O ≠ ⊤) (hOD : O ⊆ D₀) (hO₀ : 0 < μ O) :
      let u := physicalNormalizedCell μ hO hμO
      Inner.inner ℂ u (((X true).comp ((Z true).comp (Y true).adjoint) -
        (X false).comp ((Z false).comp (Y false).adjoint)) u) =
        (μ.real O)⁻¹ • ∫ x in O, ∫ y in O, R x y ∂μ ∂μ := by
    rw [← hBand true,← hBand false]
    exact A.initial_cells r w hr hw D₀ hD₀ hDU O hO hOD hμO hO₀
  obtain ⟨hInt,hS⟩ := physical_band_signed_diagonal_of_compact_supported_cells
    μ e₀ b₀ X Y Z (fun t => hK _ (hpoint t)) (fun t => hM _ (hpoint t)) R U hUS hRC hROff hXOff hCell
  have hDg : (fun x => R x x) = U.indicator (fun x =>
      (θ (p x) : ℂ) ^ 2 * (orbitRegularizedGreenDifferenceKernel G P₀ (e (p x)) (e (p x)) -
          orbitRegularizedGreenDifferenceKernel H P₀ (p x) (p x))) := by
    funext x
    by_cases hx : x ∈ U
    · have hx' : x ∈ actualOriginalEndActive s j ×ˢ (univ : Set ℝ) := hx
      simp only [R,actualOriginalEndSignedKernel,indicator_of_mem hx',indicator_of_mem hx,
        θ,p,G,H,P₀,e,pow_two]
      ring
    · have hx' : x ∉ actualOriginalEndActive s j ×ˢ (univ : Set ℝ) := hx
      simp only [R,actualOriginalEndSignedKernel,indicator_of_notMem hx',indicator_of_notMem hx]
  have hOffθ (y : OrbitSurface H) (hy : y ∉ OrbitSurface.projection H '' V) : θ y = 0 :=
    indicator_of_notMem hy _
  have hReadθ := actual_cyclic_cutoff_projection H G hHG V (W.ends j)
  rw [hDg] at hInt
  obtain ⟨hFin,hFinRead⟩ := actual_green_end_initial_trace_from_fixed_period μ U hUM s
    (actualPositiveGreenEndGenerator s j) V P.openEnd (W.saturation j) (W.fibres j)
    (W.ends j) (W.supportEnd j) r w hr hw p P.area.periodMeasure θ P.continuousObserver
    hOffθ hReadθ hInt
  change IntegrableOn F D ∧ _
  refine ⟨hFin,?_⟩
  have hJ : (∫ x in D,F x) = ∫ x, R x x ∂μ := hFinRead.trans (congrArg (fun k => ∫ x, k x ∂μ) hDg).symm
  have hTr : A.comparison (r : ℂ) = (X true).comp ((Z true).comp (Y true).adjoint) := hBand true
  have hTw : A.comparison (w : ℂ) = (X false).comp ((Z false).comp (Y false).adjoint) := hBand false
  rw [hJ,hTr,hTw]
  exact hS

end WP.V5.Spectral.SchulzeExact
