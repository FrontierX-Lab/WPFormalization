import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenPartitionModeMass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenTraceRecombine

/-! The compact and end traces use the same original partition, reference
spectral value and small eigenvector throughout the waist window. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

set_option maxHeartbeats 1100000 in
-- The original measured weights and eigenmode all live in the same dependent Hilbert carrier.
/-- The actual compact and finite end reduced traces give the correctly
normalized analytic local Green trace with its literal real Euler values. -/
theorem exists_actual_physical_local_relative_trace_of_partition
    {ι : Type} [Fintype ι] (T : Set ℝ≥0) (w : ℝ) (hw : 1 < w)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ)
    (hWC : Continuous W) (hVC : Continuous V)
    (hWB : ∀ x, ‖W x‖ ≤ 1) (hVB : ∀ x, ‖V x‖ ≤ 1)
    (core : ∀ s : T, OrbitSurface (sourceGroup s) → ℝ)
    (ends : ι → ∀ s : T, OrbitSurface (sourceGroup s) → ℝ)
    (hCore : ∀ s, Measurable (core s)) (hEnds : ∀ j s, Measurable (ends j s))
    (hSq : ∀ s q, core s q ^ 2 + ∑ j, ends j s q ^ 2 = 1)
    (hCArea : Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
      (core s (OrbitSurface.projection (sourceGroup s) x)) ^ 2))
    (u : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s) (hu : ∀ s, ‖u s‖ = 1)
    (C : T → ℂ → ℂ) (E : ι → T → ℂ → ℂ)
    (hCA : ∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2)))
    (hEA : ∀ j s, AnalyticOnNhd ℂ (E j s) (rightHalfPlane (1 / 2)))
    (hCC : Continuous (fun p : T × rightHalfPlane (1 / 2) => C p.1 p.2.val))
    (hEC : ∀ j, Continuous (fun p : T × rightHalfPlane (1 / 2) => E j p.1 p.2.val))
    (hInit : ∀ (s : T) (r : ℝ), 1 < r →
      ∃ (endDiagonal : ι → ℍ → ℂ) (complement : ι → ℝ),
        let Γ := sourceGroup s
        let D := OrbitSurface.fundamentalDomain Γ
        let π := OrbitSurface.projection Γ
        let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let J (x : ℍ) := orbitRegularizedGreenDifferenceKernel Γ
          (originalInitialGreenDifferenceProfile r w d) (π x) (π x)
        let G (x : ℍ) := ((core s (π x) ^ 2 : ℝ) : ℂ) * J x
        let K (j : ι) (x : ℍ) := ((ends j s (π x) ^ 2 : ℝ) : ℂ) * J x - endDiagonal j x
        let mC := ∫ x in D, core s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
        let mE (j : ι) := ∫ x in D, ends j s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
        let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
        OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily s r w d
          (core s) endDiagonal complement ∧
        (∑ j, complement j) = (physicalTotalCyclicGreenTail s.val A B W V (r : ℂ) -
          physicalTotalCyclicGreenTail s.val A B W V (w : ℂ)).re ∧
        IntegrableOn G D ∧ (∀ j, IntegrableOn (K j) D) ∧
        (∫ x in D, G x) = C s (r : ℂ) + (mC : ℂ) * (pole r - pole w) ∧
        ∀ j, (∫ x in D, K j x) =
          E j s (r : ℂ) + (mE j : ℂ) * (pole r - pole w)) :
    ∃ (R : T → ℂ → ℂ),
      (∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × rightHalfPlane (1 / 2) => R p.1 p.2.val) ∧
      ∀ (s : T) (r : ℝ), 1 < r → R s (r : ℂ) =
        actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val r / (2 * (r : ℂ) - 1) -
          actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val w /
            (2 * (w : ℂ) - 1) := by
  let E₀ (s : T) (z : ℂ) := ∑ j, E j s z
  have hE₀A (s : T) : AnalyticOnNhd ℂ (E₀ s) (rightHalfPlane (1 / 2)) :=
    fun z hz => Finset.analyticAt_fun_sum _ (fun j _ => hEA j s z hz)
  have hE₀C : Continuous (fun p : T × rightHalfPlane (1 / 2) => E₀ p.1 p.2.val) :=
    continuous_finsetSum _ (fun j _ => hEC j)
  apply exists_local_original_physical_relative_regular_trace literalNormalSourceFamily w hw T
    A B hA hB W V hWC hVC hWB hVB core hCArea C E₀ hCA hE₀A hCC hE₀C
  intro s r hr
  obtain ⟨J,P,hGeom,hTail,hCInt,hEInt,hCRead,hERead⟩ := hInit s r hr
  let Γ := sourceGroup s
  let D := OrbitSurface.fundamentalDomain Γ
  let π := OrbitSurface.projection Γ
  let mC := ∫ x in D, core s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
  let mE (j : ι) := ∫ x in D, ends j s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
  have hMass : mC + ∑ j, mE j = 1 := by
    have h := original_green_partition_mode_mass s.val (core s) (fun j => ends j s)
      (hCore s) (fun j => hEnds j s) (hSq s) (u s)
    simpa only [mC,mE,hu s,one_pow] using h
  refine ⟨ι,inferInstance,J,P,hGeom,hTail,?_⟩
  exact original_physical_reduced_relative_green_integral_sum s.val r w
    (core s) (fun j => ends j s) (hSq s) J (C s (r : ℂ)) (fun j => E j s (r : ℂ))
    mC mE hMass hCInt hEInt hCRead hERead

end WP.V5.Spectral.SchulzeExact
