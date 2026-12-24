import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactPhysicalTraceRecombine
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalAbelGreenKernelContinuity

/-! The finite original compact charts have one analytic reduced core
trace with the exact original fundamental-domain value. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- Finite literal physical chart trace families give the original
compact contribution and its exact share of the single small pole. -/
theorem exists_actual_original_compact_core_trace
    {ι : Type*} [Fintype ι] (T : Set ℝ≥0) (w : ℝ) (hw : 1 < w)
    (core : ∀ s : T, ActualPDE.Surface (sourceGroup s) → ℝ)
    (g : ι → ∀ s : T, ActualPDE.Surface (sourceGroup s) → ℂ)
    (hg : ∀ i s, Continuous (g i s)) (hgK : ∀ i s, HasCompactSupport (g i s))
    (hPart : ∀ s q, (∑ i, g i s q) = ((core s q ^ 2 : ℝ) : ℂ))
    (u : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s)
    (hLocal : ∀ i : ι, ∃ L : T → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => L p.1 p.2.val) ∧
      ∀ (s : T) (r : ℝ), 1 < r →
        let Γ := sourceGroup s
        let D := OrbitSurface.fundamentalDomain Γ
        let π := OrbitSurface.projection Γ
        let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let K := orbitRegularizedGreenDifferenceKernel Γ
          (originalInitialGreenDifferenceProfile r w d)
        let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
        (∫ x in D, g i s (π x) * K (π x) (π x)) = L s (r : ℂ) +
          (pole r - pole w) * (∫ x in D, g i s (π x) * (conj (u s (π x)) * u s (π x)))) :
    ∃ C : T → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => C p.1 p.2.val) ∧
      ∀ (s : T) (r : ℝ), 1 < r →
        let Γ := sourceGroup s
        let D := OrbitSurface.fundamentalDomain Γ
        let π := OrbitSurface.projection Γ
        let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let K := orbitRegularizedGreenDifferenceKernel Γ
          (originalInitialGreenDifferenceProfile r w d)
        let J (x : ℍ) := ((core s (π x) ^ 2 : ℝ) : ℂ) * K (π x) (π x)
        let m := ∫ x in D, core s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
        let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
        IntegrableOn J D ∧
          (∫ x in D, J x) = C s (r : ℂ) + (m : ℂ) * (pole r - pole w) := by
  classical
  choose L hLA hLC hRead using hLocal
  refine ⟨fun s z => ∑ i, L i s z,?_,?_,?_⟩
  · exact fun s z hz => Finset.analyticAt_fun_sum _ (fun i _ => hLA i s z hz)
  · exact continuous_finsetSum _ (fun i _ => hLC i)
  · intro s r hr
    let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    exact original_compact_physical_green_trace_finite_recombine s.val r w d
      (continuous_actual_original_abel_green_kernel s.val r w hr hw)
      (core s) (fun i => g i s) (fun i => hg i s) (fun i => hgK i s) (hPart s)
      (u s) (fun i => L i s (r : ℂ)) (fun i => hRead i s r hr)

end WP.V5.Spectral.SchulzeExact
