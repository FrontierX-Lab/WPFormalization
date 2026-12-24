import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndInitialTraceTransfer
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicCompactGreenReadout

/-! The fixed signed area measure has exactly the same original initial
end integral as the embedded complete cyclic quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The measured active period identifies the signed diagonal with its
actual quotient diagonal, including integrability on the full quotient. -/
theorem physical_fixed_period_diagonal_integral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (U : Set X) (hU : MeasurableSet U) (p : X → Y)
    (hp : MeasurePreserving p (μ.restrict U) ν) (F : Y → ℂ) (hF : AEStronglyMeasurable F ν)
    (hI : Integrable (U.indicator (F ∘ p)) μ) :
    Integrable F ν ∧ ∫ y, F y ∂ν = ∫ x, U.indicator (F ∘ p) x ∂μ := by
  have hRestrict : Integrable (F ∘ p) (μ.restrict U) := integrable_indicator_iff hU |>.mp hI
  have hMap : AEStronglyMeasurable F (Measure.map p (μ.restrict U)) := hp.map_eq ▸ hF
  have hQ : Integrable F (Measure.map p (μ.restrict U)) :=
    (integrable_map_measure hMap hp.measurable.aemeasurable).mpr hRestrict
  refine ⟨hp.map_eq ▸ hQ,?_⟩
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hMap, integral_indicator hU]
  rfl

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 1200000 in
-- The two exact quotient kernels and the original FD use the same marked cyclic subgroup.
/-- In an actual marked end, the finite trace diagonal on the fixed
physical signed area plane transfers all the way to the original FD. -/
theorem actual_green_end_initial_trace_from_fixed_period
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (s : ℝ≥0) (γ : sourceGroup s) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : Subgroup.zpowers γ, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection (sourceGroup s) x = OrbitSurface.projection (sourceGroup s) y →
      ∃ g : Subgroup.zpowers γ, g • x = y)
    (J : OrbitSurface (sourceGroup s) → ℝ)
    (hJ : tsupport J ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let Γ := sourceGroup s
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hHΓ : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHΓ
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHΓ
    let π := OrbitSurface.projection Γ
    let q := OrbitSurface.projection H
    let e := SubgroupLoops.inclusion H Γ hHΓ
    let P := originalInitialGreenDifferenceProfile r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    let F (x : ℍ) := ((J (π x) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s r w x -
      originalLocalizedCyclicGreenDiagonal γ P (actualGreenEndCutoffLift V J) x
    ∀ (p : X → OrbitSurface H) (hp : MeasurePreserving p (μ.restrict U) (OrbitSurface.area H))
      (θ : OrbitSurface H → ℝ), Continuous θ →
      (∀ y ∉ q '' V, θ y = 0) → (∀ x ∈ V, θ (q x) = J (π x)) →
      let D (y : OrbitSurface H) : ℂ := (θ y : ℂ) ^ 2 *
        (orbitRegularizedGreenDifferenceKernel Γ P (e y) (e y) -
          orbitRegularizedGreenDifferenceKernel H P y y)
      Integrable (U.indicator (D ∘ p)) μ →
        IntegrableOn F (OrbitSurface.fundamentalDomain Γ) ∧
          (∫ x in OrbitSurface.fundamentalDomain Γ,F x) = ∫ x, U.indicator (D ∘ p) x ∂μ := by
  intro Γ H hHΓ π q e P F p hp θ hθ hOff hRead D hI
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHΓ
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHΓ
  have hK := continuous_actual_abel_green_kernel_of_original_group Γ r w hr hw
  have hL := continuous_actual_abel_green_kernel_of_original_group H r w hr hw
  have hD : Continuous D :=
    ((Complex.continuous_ofReal.comp hθ).pow 2).mul
      ((hK.comp (e.continuous.prodMk e.continuous)).sub
        (hL.comp (continuous_id.prodMk continuous_id)))
  obtain ⟨hInt,hIntRead⟩ := physical_fixed_period_diagonal_integral μ (OrbitSurface.area H)
    U hU p hp D hD.aestronglyMeasurable hI
  have hOffD (y : OrbitSurface H) (hy : y ∉ q '' V) : D y = 0 := by
    simp [D,hOff y hy]
  have hReadD (x : ℍ) (hx : x ∈ V) : D (q x) = ((J (π x) ^ 2 : ℝ) : ℂ) *
      (actualGreenInitialRelativeDiagonal s r w x -
        orbitRegularizedGreenDifferenceKernel H P (q x) (q x)) := by
    change (θ (q x) : ℂ) ^ 2 * _ = _
    rw [hRead x hx,Complex.ofReal_pow]
    rfl
  obtain ⟨hFin,hFinRead⟩ := actual_green_end_initial_trace_transfer s γ V hV hSat hFibre J hJ
    r w hr hw D hInt hOffD hReadD
  exact ⟨hFin,hFinRead.trans hIntRead⟩

end WP.V5.Spectral.SchulzeExact
