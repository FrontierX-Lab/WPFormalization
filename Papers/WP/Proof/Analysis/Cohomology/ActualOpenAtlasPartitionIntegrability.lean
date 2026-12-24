import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasPartitionStokes

/-! The terms used in the quotient-chart Stokes argument are integrable
from smoothness and the support of the original chart cutoffs. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

namespace WP.Geometry.Cohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem contDiffOn_cutoffDerivative {U : Set E} (hU : IsOpen U)
    {χ : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (realExteriorCutoffDerivative χ α) U := by
  let Alt := alternatizeUncurryFinCLM ℝ E ℝ (n := n)
  have hD (β : E → E [⋀^Fin n]→L[ℝ] ℝ) (hβ : ContDiffOn ℝ ∞ β U) :
      ContDiffOn ℝ ∞ (extDeriv β) U :=
    Alt.contDiff.comp_contDiffOn (hβ.fderiv_of_isOpen hU (by simp))
  apply ((hD _ (hχ.smul hα)).sub (hχ.smul (hD _ hα))).congr
  intro x hx
  have hχx := (hχ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hαx := (hα.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  change realExteriorCutoffDerivative χ α x = extDeriv (fun y => χ y • α y) x - χ x • extDeriv α x
  rw [extDeriv_chartCutoff hχx hαx]
  abel

private theorem cutoffDerivative_eq_zero_outside {χ : E → ℝ}
    (α : E → E [⋀^Fin n]→L[ℝ] ℝ) {x : E} (hx : x ∉ tsupport χ) :
    realExteriorCutoffDerivative χ α x = 0 := by
  have hZero := notMem_tsupport_iff_eventuallyEq.mp hx
  have hFDeriv : fderiv ℝ χ x = 0 :=
    (hZero.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : ℝ))
  simp only [realExteriorCutoffDerivative, hFDeriv, ContinuousLinearMap.zero_smulRight,
    ← alternatizeUncurryFinCLM_apply, _root_.map_zero]

/-- If the differentiated weight is compactly supported in the chart, an
arbitrary second weight smooth on that chart preserves integrability. -/
theorem integrable_cutoffDerivative_withWeight [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {χ η : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hχ : ContDiffOn ℝ ∞ χ U) (hη : ContDiffOn ℝ ∞ η U)
    (hSupp : HasCompactSupport χ) (hSub : tsupport χ ⊆ U)
    (hα : ContDiffOn ℝ ∞ α U) (v : Fin (n + 1) → E) :
    Integrable (fun x => (η x • realExteriorCutoffDerivative χ α x) v) μ := by
  let ev := ContinuousAlternatingMap.apply ℝ E ℝ v
  let f := fun x => ev (η x • realExteriorCutoffDerivative χ α x)
  have hZeros {x : E} (hx : x ∉ tsupport χ) : f x = 0 := by
    simp [f, cutoffDerivative_eq_zero_outside α hx]
  have hCompact : HasCompactSupport f := by
    apply hSupp.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    exact hx (hZeros h)
  have hSmooth : ContDiffOn ℝ ∞ f U :=
    ev.contDiff.comp_contDiffOn (hη.smul (contDiffOn_cutoffDerivative hU hχ hα))
  have hContinuous : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact (hSmooth.contDiffAt (hU.mem_nhds hx)).continuousAt
    · have hNear := isClosed_closure.isOpen_compl.mem_nhds (show x ∉ tsupport χ from fun h =>
        hx (hSub h))
      have hEq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hNear] with y hy
        exact hZeros hy
      exact continuousAt_const.congr hEq.symm
  exact hContinuous.integrable_of_hasCompactSupport hCompact

/-- If the undifferentiated weight is compactly supported in the chart,
only smoothness of the differentiated weight on the chart is required. -/
theorem integrable_weightedCutoffDerivative [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {χ η : E → ℝ} {α : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hχ : ContDiffOn ℝ ∞ χ U) (hη : ContDiff ℝ ∞ η)
    (hSupp : HasCompactSupport η) (hSub : tsupport η ⊆ U)
    (hα : ContDiffOn ℝ ∞ α U) (v : Fin (n + 1) → E) :
    Integrable (fun x => (η x • realExteriorCutoffDerivative χ α x) v) μ :=
  integrable_chartCutoff_coefficient hU hη hSupp hSub
    (contDiffOn_cutoffDerivative hU hχ hα) v

end WP.Geometry.Cohomology

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

variable {ι A : Type} [Fintype ι] {n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint (n + 1))}

/-- The original differential integrates to zero under the smooth partition
and the compatible oriented lifts of its supported overlap pieces. -/
theorem topIntegral_differential_of_smooth_partition_lifts (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    [∀ i j, Fintype (K i j)] [∀ i j, Nonempty (K i j)]
    (W : ι → ι → Set (RealChartPoint (n + 1))) (hW : ∀ i j, MeasurableSet (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint (n + 1) → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (C.chart i))
    (α : C.forms n) (θ : ι → ι → RealChartTopForm (n + 1)) :
    let cutoffTerm := fun i => realExteriorCutoffDerivative (P.weight i) (α.val i)
    let targetTerm := fun i j =>
      realChartWeight (P.weight j) (realExteriorCutoffDerivative (ρ j i) (α.val j))
    (∀ i j s x, x ∈ W i j →
      (realChartWeight (ρ i j) (cutoffTerm i) ((L i j).map s x)).compContinuousLinearMap
        ((L i j).differential s x) = θ i j x) →
    (∀ i j s x, x ∈ W i j →
      (targetTerm i j ((R i j).map s x)).compContinuousLinearMap
        ((R i j).differential s x) = θ i j x) →
    (∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) →
      realChartWeight (ρ i j) (cutoffTerm i) x (Pi.basisFun ℝ (Fin (n + 1))) = 0) →
    (∀ i j x, x ∈ C.chart j \ (⋃ s, (R i j).map s '' W i j) →
      targetTerm i j x (Pi.basisFun ℝ (Fin (n + 1))) = 0) →
    P.topIntegral G (C.differential n α) = 0 := by
  intro cutoffTerm targetTerm hLeft hRight hLeftZero hRightZero
  have hDiff (i j : ι) (x : RealChartPoint (n + 1)) (hx : x ∈ C.chart i) :
      DifferentiableAt ℝ (ρ i j) x :=
    ((hSmooth i j).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)
  apply P.topIntegral_differential_of_partition_lifts G K W hW L R ρ hOne hDiff α θ
    hLeft hRight hLeftZero hRightZero
  · intro i j
    exact integrable_cutoffDerivative_withWeight (C.chartOpen i) (P.smooth i).contDiffOn
      (hSmooth i j) (P.compact i) (P.subordinate i) (α.property.1 i) _
  · intro i j
    exact integrable_weightedCutoffDerivative (C.chartOpen j) (hSmooth j i)
      (P.smooth j) (P.compact j) (P.subordinate j) (α.property.1 j) _

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
