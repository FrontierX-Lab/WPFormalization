import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndFactorization
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndSignedPeriodCellPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFixedPeriodPoleMass

/-! The same actual nested operator has its literal compact-cell
Green kernel and the corresponding original observed pole mode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

variable {s : ℝ≥0} {j : Fin 3} {V : Set ℍ} {J : OrbitSurface (sourceGroup s) → ℝ}
  {L : ActualOriginalEndCutoffLevels} {P : ActualOriginalEndReferenceGeometry s j V J L}
  {K M : ℂ → Lp ℂ 2 (literalPinchingBandArea L.kappaInner L.outerOuter) →L[ℂ]
      Lp ℂ 2 literalPinchingFullArea}

/-- The actual observer multiplies both auxiliary cutoff profiles by
one on its support, using their literal original nesting. -/
theorem actual_original_end_observer_products (P : ActualOriginalEndReferenceGeometry s j V J L) :
    let θ := actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J
    let χ := actualCyclicCutoff _ _ (actual_original_end_model_le s j) V P.profiles.outer
    let κ := actualCyclicCutoff _ _ (actual_original_end_model_le s j) V P.profiles.kappa
    (∀ q, θ q * χ q = θ q) ∧ ∀ q, θ q * κ q = θ q := by
  intro θ χ κ
  have h (q : OrbitSurface (actualOriginalEndModel s j)) (hq : θ q ≠ 0) : χ q = 1 ∧ κ q = 1 := by
    have hκ : κ q ≠ 0 := by
      intro hz
      have he := P.nestedValues q
      change χ q * (κ q * θ q) = θ q at he
      rw [hz,zero_mul,mul_zero] at he
      exact hq he.symm
    have hCast : (κ q : ℂ) ≠ 0 := fun hz => hκ (Complex.ofReal_eq_zero.mp hz)
    have hχ : χ q = 1 := P.outerOne q (subset_tsupport _ hCast)
    have he := P.nestedValues q
    change χ q * (κ q * θ q) = θ q at he
    rw [hχ,one_mul] at he
    refine ⟨hχ,?_⟩
    apply mul_right_cancel₀ hq
    exact he.trans (one_mul _).symm
  constructor <;> intro q <;> by_cases hq : θ q = 0
  · rw [hq,zero_mul]
  · rw [(h q hq).1,mul_one]
  · rw [hq,zero_mul]
  · rw [(h q hq).2,mul_one]

/-- The true fixed-period compression of the original inverse minus
its own cyclic model at one spectral parameter. -/
def ActualOriginalEndFactorization.comparison
    (A : ActualOriginalEndFactorization s j V J L P K M) (z : ℂ) :
    Lp ℂ 2 literalPinchingFullArea →L[ℂ] Lp ℂ 2 literalPinchingFullArea :=
  let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s) (z*(1-z))
  let H := actualOriginalEndModel s j
  let S := partialResolvent (laplacian H (closedDifferentialGraph_singleValued H)) (z*(1-z))
  let T := A.observe.comp (A.outer.comp (R.comp (A.inner.adjoint.comp A.observe))) -
    A.observe.comp (S.comp A.observe)
  A.period.toContinuousLinearMap.comp (T.comp A.period.toContinuousLinearMap.adjoint)

/-- The exact two-parameter original/cyclic Green kernel with its true
physical localizations on the active signed period. -/
def actualOriginalEndSignedKernel (s : ℝ≥0) (j : Fin 3) (V : Set ℍ)
    (J : OrbitSurface (sourceGroup s) → ℝ) (r w : ℝ) (x y : ℝ × ℝ) : ℂ :=
  let H := actualOriginalEndModel s j
  let e := SubgroupLoops.inclusion H (sourceGroup s) (actual_original_end_model_le s j)
  let θ := actualCyclicCutoff H (sourceGroup s) (actual_original_end_model_le s j) V J
  let U := actualOriginalEndActive s j ×ˢ (univ : Set ℝ)
  let q := OrbitSurface.projection H ∘ actualOriginalEndPoint s j
  let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
  U.indicator (fun x => U.indicator (fun y =>
    (θ (q x) : ℂ) * (orbitRegularizedGreenDifferenceKernel (sourceGroup s) P (e (q x)) (e (q y)) -
      orbitRegularizedGreenDifferenceKernel H P (q x) (q y)) * (θ (q y) : ℂ)) y) x

set_option maxHeartbeats 1300000 in
-- The original kernel is read exactly on the positive finite cell inside a single compact chart test.
/-- On each positive finite measurable part of a compact physical
cell, the signed nested original comparison gives the true Green double integral. -/
theorem ActualOriginalEndFactorization.initial_cells
    (A : ActualOriginalEndFactorization s j V J L P K M)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (D : Set (ℝ × ℝ)) (hD : IsCompact D)
    (hDU : D ⊆ actualOriginalEndActive s j ×ˢ (univ : Set ℝ))
    (O : Set (ℝ × ℝ)) (hO : MeasurableSet O) (hOD : O ⊆ D)
    (hμO : literalPinchingFullArea O ≠ ∞) (hO₀ : 0 < literalPinchingFullArea O) :
    let μ := literalPinchingFullArea
    let u := physicalNormalizedCell μ hO hμO
    Inner.inner ℂ u ((A.comparison (r : ℂ) - A.comparison (w : ℂ)) u) = (μ.real O)⁻¹ •
      ∫ x in O, ∫ y in O, actualOriginalEndSignedKernel s j V J r w x y ∂μ ∂μ := by
  intro μ u
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let e := SubgroupLoops.inclusion H G hHG
  let g := (actualPositiveGreenEndGenerator s j : SL(2, ℝ))
  let p := actualOriginalEndPoint s j
  let U := actualOriginalEndActive s j ×ˢ (univ : Set ℝ)
  let θ := actualCyclicCutoff H G hHG V J
  let χ := actualCyclicCutoff H G hHG V P.profiles.outer
  let κ := actualCyclicCutoff H G hHG V P.profiles.kappa
  have hU : MeasurableSet U := P.area.activeMeasurable.prod MeasurableSet.univ
  have hOff (x : OrbitSurface H) (hx : x ∉ OrbitSurface.projection H '' V) : θ x = 0 :=
    indicator_of_notMem hx _
  have hPC := (OrbitSurface.continuous_projection H).comp_continuousOn (P.area.chartContinuous.mono hDU)
  obtain ⟨hχ,hκ⟩ := actual_original_end_observer_products P
  have h := actual_end_signed_period_cell_pairing μ U hU s H g rfl hHG (closedDifferentialGraph_singleValued H)
    V P.openEnd P.saturates P.fibres θ χ κ P.continuousObserver P.boundedObserver hOff hχ hκ
    A.outer A.inner A.outerReadout A.innerReadout A.observe A.observeAdjoint A.observeReadout
    (OrbitSurface.projection H ∘ p) P.area.periodMeasure A.period.toContinuousLinearMap A.periodReadout
    D hD hPC O hO (hOD.trans hDU) hOD hμO hO₀ r w hr hw
  let q := OrbitSurface.projection H ∘ p
  let P₀ := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
  let F (x y : OrbitSurface H) := (θ x : ℂ) *
    (orbitRegularizedGreenDifferenceKernel G P₀ (e x) (e y) -
      orbitRegularizedGreenDifferenceKernel H P₀ x y) * (θ y : ℂ)
  have h' : Inner.inner ℂ u ((A.comparison (r : ℂ) - A.comparison (w : ℂ)) u) =
      (μ.real O)⁻¹ • (∫ x in O, ∫ y in O, F (q x) (q y) ∂μ ∂μ) := by
    simp only [ActualOriginalEndFactorization.comparison,sub_apply,map_sub,comp_apply] at h ⊢
    convert h using 2 <;> abel
  rw [h']
  congr 1
  apply setIntegral_congr_fun hO
  intro x hx
  apply setIntegral_congr_fun hO
  intro y hy
  simp only [actualOriginalEndSignedKernel,indicator_of_mem (hDU (hOD hx)),indicator_of_mem (hDU (hOD hy))]
  rfl

/-- The fixed physical eigenvector carries exactly the corresponding
original squared cutoff mass and its off-pole operator residue. -/
theorem ActualOriginalEndFactorization.observed_mode_mass
    (A : ActualOriginalEndFactorization s j V J L P K M)
    (hJ : tsupport J ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (u : normalSourceHilbert literalNormalSourceFamily s) :
    let v := A.period (A.observe (A.outer u))
    let O₁ := A.period.toContinuousLinearMap.comp (A.observe.comp A.outer)
    let O₂ := A.period.toContinuousLinearMap.comp (A.observe.comp A.inner)
    O₁.comp ((rankOne ℂ u u).comp O₂.adjoint) = rankOne ℂ v v ∧
      ‖v‖ ^ 2 = ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
        J (OrbitSurface.projection (sourceGroup s) x) ^ 2 * ‖u (OrbitSurface.projection (sourceGroup s) x)‖ ^ 2 := by
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let θ := actualCyclicCutoff H G hHG V J
  let χ := actualCyclicCutoff H G hHG V P.profiles.outer
  let κ := actualCyclicCutoff H G hHG V P.profiles.kappa
  obtain ⟨hχ,hκ⟩ := actual_original_end_observer_products P
  obtain ⟨hU,hUU⟩ := actual_nested_end_observer_readouts H G hHG θ χ κ hχ hκ A.observe A.outer A.inner
    A.observeReadout A.outerReadout A.innerReadout
  exact actual_fixed_period_pole_is_observed_rankOne literalPinchingFullArea H G hHG V P.openEnd
    P.saturates P.fibres J hJ θ (fun _ hx => indicator_of_notMem hx _)
    (actual_cyclic_cutoff_projection H G hHG V J) A.period (A.observe.comp A.outer) (A.observe.comp A.inner)
    hUU u (hU u)

end WP.V5.Spectral.SchulzeExact
