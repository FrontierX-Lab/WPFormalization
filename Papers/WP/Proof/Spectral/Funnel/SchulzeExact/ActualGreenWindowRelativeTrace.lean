import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenWindowSliceCompactTrace

/-! The original localized end traces use the same marked words, end
regions and squared observers as the original compact trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ModelZeta
open scoped MatrixGroups UpperHalfPlane NNReal Topology BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The three actual regular end traces, including their original
initial kernel readouts and localization of the actual simple pole. -/
def ActualGreenWindowEndTrace (S : Set ℝ≥0) (w : ℝ) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s) : Prop :=
  ∃ E : Fin 3 → S → ℂ → ℂ,
    (∀ j s, AnalyticOnNhd ℂ (E j s) (rightHalfPlane (1 / 2))) ∧
    (∀ j, Continuous (fun p : S × rightHalfPlane (1 / 2) => E j p.1 p.2.val)) ∧
    ∀ (j : Fin 3) (s : S) (r : ℝ), 1 < r →
      let Γ := sourceGroup s
      let π := OrbitSurface.projection Γ
      let D := OrbitSurface.fundamentalDomain Γ
      let J := (P s).ends j
      let G (x : ℍ) := ((J (π x) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s.val r w x -
        actualPositiveGreenMarkedDiagonal s.val (P s).markedRegion (P s).ends r w j x
      IntegrableOn G D ∧ (∫ x in D,G x) =
        E j s (r : ℂ) + (actualGreenObservedModeMass s.val J (u s.val) : ℂ) *
          (actualGreenInitialPoleValue s.val r - actualGreenInitialPoleValue s.val w)

/-- Once the three original analytic end traces are evaluated, their
restriction to the compact-core window gives the actual local trace
with its original real Euler normalization. -/
theorem exists_actual_green_window_relative_trace
    (s₀ : ℝ≥0) (S : Set ℝ≥0) (hS : IsCompact S) (hN : S ∈ 𝓝 s₀)
    (w : ℝ) (hw : 1 < w) (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (A B e m A₁ B₁ A₂ B₂ : ℝ) (hB : 0 < B) (hBA : B < A)
    (he : 0 < e) (hem : e < m) (hm : m < 1 / 4)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, ‖u s‖ = 1)
    (huPole : ∀ s ∈ S,
      normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s))
    (hEnd : ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ s₀ ∈ U ∧ ∃ R : U → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : U × rightHalfPlane (1 / 2) => R p.1 p.2.val) ∧
      ∀ (s : U) (r : ℝ), 1 < r → R s (r : ℂ) =
        actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val r / (2 * (r : ℂ) - 1) -
          actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val w /
            (2 * (w : ℂ) - 1) := by
  obtain ⟨T,hTS,hT,_,hArea,C,hCA,hCC,hCRead⟩ :=
    exists_actual_green_window_slice_compact_trace s₀ S hS hN w hw hwRef A B e m A₁ B₁ A₂ B₂
      hB hBA he hem hm P u huPole
  obtain ⟨E,hEA,hEC,hERead⟩ := hEnd
  let j (s : T) : S := ⟨s.val,hTS s.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let V (s : T) := (P (j s)).markedRegion
  let core (s : T) := (P (j s)).core
  let ends (s : T) := (P (j s)).ends
  exact exists_actual_marked_window_relative_trace s₀ T hT w hw A B e m hB hBA he hem
    V core ends (fun s => (P (j s)).continuousCore) (fun s => (P (j s)).continuousEnds)
    (fun s => (P (j s)).squarePartition) hArea (fun s => u s.val)
    (fun s => hu s.val (hTS s.property)) C (fun k s => E k (j s)) hCA
    (fun k s => hEA k (j s)) hCC (fun k => (hEC k).comp
      ((hj.comp continuous_fst).prodMk continuous_snd))
    (fun s r hr => (P (j s)).initialReadout r w hr hw)
    hCRead (fun k s r hr => hERead k (j s) r hr)

end WP.V5.Spectral.SchulzeExact
