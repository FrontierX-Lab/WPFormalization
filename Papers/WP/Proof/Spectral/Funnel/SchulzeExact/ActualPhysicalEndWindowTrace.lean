import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenWindowRelativeTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalPoleParameter
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AnalyticMovingCyclicTrace

/-! The signed physical period traces and the measured small-mode
masses are assembled on the exact original partition window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Task2.CriticalMoving.Next

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private def realInitialParameter (r : ℝ) (hr : 1 < r) : RightSpectralParameter :=
  ⟨(r : ℂ), by change (1 / 2 : ℝ) < (r : ℂ).re; rw [Complex.ofReal_re]; linarith⟩

private theorem realInitialParameter_ne_pole (s : ℝ≥0) (r : ℝ) (hr : 1 < r) :
    realInitialParameter r hr ≠ actualNormalPoleParameter s := by
  intro h
  have ht := actual_normal_pole_parameter_value s
  rw [← h] at ht
  have hNonneg : 0 ≤ modelEnergy s.val := by
    rcases lt_or_eq_of_le s.property with hs | hs
    · exact (modelEnergy_positive _ hs).le
    · rw [← hs,modelEnergy_at_zero]
  have hVal := congrArg Complex.re ht
  have hNeg : r * (1 - r) < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans hr) (sub_neg.mpr hr)
  change ((r : ℂ) * (1 - (r : ℂ))).re = ((modelEnergy s.val : ℝ) : ℂ).re at hVal
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul] at hVal
  rw [Complex.ofReal_re,Complex.ofReal_re] at hVal
  exact (not_lt_of_ge hNonneg) (hVal ▸ hNeg)

set_option maxHeartbeats 1600000 in
-- The chosen period and moving pole use two locally compact subtypes.
/-- The physical Green and pole traces give the exact localized original
end traces with the same period integrals, cutoff and normalized mode. -/
theorem actual_green_window_end_trace_of_physical_readouts
    (S : Set ℝ≥0) (hS : IsCompact S) (w : ℝ) (hw : 1 < w)
    (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (a b : Fin 3 → S → ℂ → ℂ)
    (ha : ∀ j s, AnalyticOnNhd ℂ (a j s) (rightHalfPlane (1 / 2)))
    (hb : ∀ j s, AnalyticOnNhd ℂ (b j s) (rightHalfPlane (1 / 2)))
    (haC : ∀ j, ContinuousOn (fun p : S × ℂ => a j p.1 p.2) {p | (1 / 2 : ℝ) < p.2.re})
    (hbC : ∀ j, ContinuousOn (fun p : S × ℂ => b j p.1 p.2) {p | (1 / 2 : ℝ) < p.2.re})
    (hMass : ∀ j (s : S), b j s (actualNormalPoleParameter s.val).val =
      ((actualGreenObservedModeMass s.val ((P s).ends j) (u s.val) : ℝ) : ℂ))
    (hInit : ∀ (j : Fin 3) (s : S) (r : ℝ), 1 < r →
      let Γ := sourceGroup s
      let π := OrbitSurface.projection Γ
      let D := OrbitSurface.fundamentalDomain Γ
      let J := (P s).ends j
      let G (x : ℍ) := ((J (π x) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s.val r w x -
        actualPositiveGreenMarkedDiagonal s.val (P s).markedRegion (P s).ends r w j x
      IntegrableOn G D ∧ (∫ x in D, G x) =
        (a j s (r : ℂ) + actualGreenInitialPoleValue s.val r * b j s (r : ℂ)) -
        (a j s (w : ℂ) + actualGreenInitialPoleValue s.val w * b j s (w : ℂ))) :
    ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let p (s : S) := actualNormalPoleParameter s.val
  let M (j : Fin 3) (s : S) : ℂ := actualGreenObservedModeMass s.val ((P s).ends j) (u s.val)
  have hp : Continuous p := continuous_actual_normal_pole_parameter.comp continuous_subtype_val
  let w₀ := realInitialParameter w hw
  have hw₀ (s : S) : w₀ ≠ p s := realInitialParameter_ne_pole s.val w hw
  choose E hEA hEC hRead using fun j =>
    exists_analytic_relative_cyclic_trace_of_matched_pole p hp w₀ hw₀ (a j) (b j) (M j)
      (ha j) (hb j) (haC j) (hbC j) (hMass j)
  refine ⟨E,hEA,hEC,?_⟩
  intro j s r hr
  obtain ⟨hInt,hEval⟩ := hInit j s r hr
  refine ⟨hInt,?_⟩
  let r₀ := realInitialParameter r hr
  have hr₀ : r₀ ≠ p s := realInitialParameter_ne_pole s.val r hr
  have hEq := hRead j s r₀ hr₀
  dsimp only [p,r₀,w₀,realInitialParameter] at hEq
  rw [actual_normal_pole_parameter_value] at hEq
  change E j s (r : ℂ) =
    (a j s (r : ℂ) + actualGreenInitialPoleValue s.val r * b j s (r : ℂ)) -
    (a j s (w : ℂ) + actualGreenInitialPoleValue s.val w * b j s (w : ℂ)) -
    M j s * (actualGreenInitialPoleValue s.val r - actualGreenInitialPoleValue s.val w) at hEq
  rw [hEval,hEq]
  change _ = _ - M j s * _ + M j s * _
  ring

end WP.V5.Spectral.SchulzeExact
