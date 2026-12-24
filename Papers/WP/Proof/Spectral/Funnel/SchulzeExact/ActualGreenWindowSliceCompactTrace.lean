import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteGreenWindowSlice
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompletePartitionCompactTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedWindowTraceAssembly

/-! The exact compact trace follows from the chosen original slices
that also determine the auxiliary end operators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal Topology BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The core of the very same original physical slices used to define
the end operators gives the area and the reduced compact trace. -/
theorem exists_actual_green_window_slice_compact_trace
    (s₀ : ℝ≥0) (S : Set ℝ≥0) (hS : IsCompact S) (hN : S ∈ 𝓝 s₀)
    (w : ℝ) (hw : 1 < w) (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (A B e m A₁ B₁ A₂ B₂ : ℝ) (hB : 0 < B) (hBA : B < A)
    (he : 0 < e) (hem : e < m) (hm : m < 1 / 4)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    ∃ (T : Set ℝ≥0) (hTS : T ⊆ S), T ∈ 𝓝 s₀ ∧ IsCompact T ∧
      Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
        (P ⟨s.val,hTS s.property⟩).core (OrbitSurface.projection (sourceGroup s) x) ^ 2) ∧
      ∃ C : T → ℂ → ℂ,
        (∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2))) ∧
        Continuous (fun p : T × rightHalfPlane (1 / 2) => C p.1 p.2.val) ∧
        ∀ (s : T) (r : ℝ), 1 < r →
          let Γ := sourceGroup s
          let π := OrbitSurface.projection Γ
          let D := OrbitSurface.fundamentalDomain Γ
          let θ := (P ⟨s.val,hTS s.property⟩).core
          let G (x : ℍ) := ((θ (π x) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s.val r w x
          IntegrableOn G D ∧ (∫ x in D,G x) = C s (r : ℂ) +
            (actualGreenObservedModeMass s.val θ (u s.val) : ℂ) *
              (actualGreenInitialPoleValue s.val r - actualGreenInitialPoleValue s.val w) := by
  classical
  let θ (s : ℝ≥0) : OrbitSurface (sourceGroup s) → ℝ := if hs : s ∈ S then (P ⟨s,hs⟩).core else 0
  let χ (s : ℝ≥0) (j : Fin 3) : OrbitSurface (sourceGroup s) → ℝ :=
    if hs : s ∈ S then (P ⟨s,hs⟩).ends j else 0
  let V (s : ℝ≥0) : Set ℍ := if hs : s ∈ S then (P ⟨s,hs⟩).markedRegion else ∅
  have hθ (s : ℝ≥0) (hs : s ∈ S) : θ s = (P ⟨s,hs⟩).core := dite_eq_left hs
  have hχ (s : ℝ≥0) (hs : s ∈ S) (j : Fin 3) : χ s j = (P ⟨s,hs⟩).ends j := dite_eq_left hs
  have hV (s : ℝ≥0) (hs : s ∈ S) : V s = (P ⟨s,hs⟩).markedRegion := dite_eq_left hs
  have hSupp (s : ℝ≥0) (hs : s ∈ S) (j : Fin 3) :
      tsupport (χ s j) ⊆ OrbitSurface.projection (sourceGroup s) ''
        actualPositiveGreenEndRegion s (V s) j := by
    rw [hχ s hs,hV s hs]
    exact (P ⟨s,hs⟩).supportEnd j
  obtain ⟨T,hT,hTK,hTS,hArea,C,hCA,hCC,hRead⟩ :=
    exists_actual_complete_partition_compact_trace s₀ S hS hN w hw hwRef θ χ V
      (fun s hs => hθ s hs ▸ (P ⟨s,hs⟩).continuousCore)
      (fun s hs => hχ s hs (Fin.last 2) ▸ (P ⟨s,hs⟩).continuousEnds (Fin.last 2))
      (by intro s hs q; simp only [hθ s hs,hχ s hs]; exact (P ⟨s,hs⟩).squarePartition q)
      A B (1/4) e m hB hBA he hem hm
      (by intro s hs i q hq; rw [hχ s hs]; exact (P ⟨s,hs⟩).ordinaryPlateau i q hq)
      (by intro i s hs y; rw [hχ s hs]; exact (P ⟨s,hs⟩).ordinaryReadout i y)
      (by
        intro i s hs q hq
        apply image_eq_zero_of_notMem_tsupport
        intro h
        apply hq
        simpa only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc] using
          hSupp s hs i.castSucc h)
      (by
        intro s hs hPos a t
        rw [hV s hs,hχ s hs]
        exact (P ⟨s,hs⟩).markedReadoutPositive hPos a t)
      (by intro hs a t ha; rw [hV _ hs,hχ _ hs]; exact (P ⟨0,hs⟩).markedReadoutZero rfl a t ha)
      (by
        intro s hs q hq
        apply image_eq_zero_of_notMem_tsupport
        intro h
        apply hq
        simpa only [actualPositiveGreenEndRegion,Fin.lastCases_last] using
          hSupp s hs (Fin.last 2) h)
      (by
        intro s hs hPos x hx
        rw [hχ s hs]
        exact (P ⟨s,hs⟩).markedExterior hPos x hx) u hu
  refine ⟨T,hTS,hT,hTK,?_,C,hCA,hCC,?_⟩
  · apply hArea.congr
    intro s
    rw [hθ s.val (hTS s.property)]
  · intro s r hr
    have h := hRead s r hr
    dsimp only at h ⊢
    simpa only [hθ s.val (hTS s.property),actualGreenInitialRelativeDiagonal,
      actualGreenObservedModeMass,actualGreenInitialPoleValue] using h

end WP.V5.Spectral.SchulzeExact
