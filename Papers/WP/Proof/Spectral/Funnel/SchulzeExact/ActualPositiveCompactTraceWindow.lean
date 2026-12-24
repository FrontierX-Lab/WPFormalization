import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualLiteralPositiveGreenPartitionWindow
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCutoffRetained
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingCompactCoreTrace

/-! The exact positive physical partitions themselves determine the
compact core trace on a genuine local parameter neighborhood. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.ModelZeta

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

set_option maxHeartbeats 1550000 in
/-- A chosen actual positive partition on the original source suffices
for its actual compact reduced trace and original local area. -/
theorem exists_actual_positive_compact_trace_window
    (s₀ : ℝ≥0) (S : Set ℝ≥0) (hS : IsCompact S) (hN : S ∈ 𝓝 s₀)
    (hPos : ∀ s : S, 0 < s.val.val)
    (A B e m : ℝ) (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m < 1/4)
    (P : ∀ s : S, ActualLiteralPositiveGreenPartition s.val (hPos s) A B e m)
    (w : ℝ) (hw : 1 < w) (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    ∃ (T : Set ℝ≥0) (hTS : T ⊆ S), T ∈ 𝓝 s₀ ∧ IsCompact T ∧
      let θ (s : T) := (P ⟨s,hTS s.property⟩).core
      Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
        (θ s (OrbitSurface.projection (sourceGroup s) x)) ^ 2) ∧
      ∃ C : T → ℂ → ℂ,
        (∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2))) ∧
        Continuous (fun p : T × RightSpectralParameter => C p.1 p.2.val) ∧
        ∀ (s : T) (r : ℝ), 1 < r →
          let Γ := sourceGroup s
          let D := OrbitSurface.fundamentalDomain Γ
          let π := OrbitSurface.projection Γ
          let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
          let K := orbitRegularizedGreenDifferenceKernel Γ (originalInitialGreenDifferenceProfile r w d)
          let J (x : ℍ) := ((θ s (π x) ^ 2 : ℝ) : ℂ) * K (π x) (π x)
          let m := ∫ x in D, θ s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
          let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
          IntegrableOn J D ∧
            (∫ x in D, J x) = C s (r : ℂ) + (m : ℂ) * (pole r - pole w) := by
  classical
  let θ (s : ℝ≥0) : OrbitSurface (sourceGroup s) → ℝ :=
    if hs : s ∈ S then (P ⟨s,hs⟩).core else 0
  let χ (s : ℝ≥0) : Fin 3 → OrbitSurface (sourceGroup s) → ℝ :=
    if hs : s ∈ S then (P ⟨s,hs⟩).ends else 0
  let V (s : ℝ≥0) : Set ℍ := if hs : s ∈ S then (P ⟨s,hs⟩).waistRegion else ∅
  have hZero (h : 0 ∈ S) : False := by
    have hh := hPos ⟨0,h⟩
    change (0 : ℝ) < 0 at hh
    exact (lt_irrefl _ hh)
  have hΘ (s : ℝ≥0) (hs : s ∈ S) : θ s = (P ⟨s,hs⟩).core := dite_eq_left hs
  have hχ (s : ℝ≥0) (hs : s ∈ S) : χ s = (P ⟨s,hs⟩).ends := dite_eq_left hs
  have hV (s : ℝ≥0) (hs : s ∈ S) : V s = (P ⟨s,hs⟩).waistRegion := dite_eq_left hs
  have hSq (s : ℝ≥0) (hs : s ∈ S) : ∀ q, θ s q ^ 2 + ∑ j, χ s j q ^ 2 = 1 := by
    rw [hΘ s hs,hχ s hs]
    exact (P ⟨s,hs⟩).squarePartition
  have hOut (s : ℝ≥0) (hs : s ∈ S) (hp : 0 < s.val) :
      ∀ x ∉ WP.V5.Local.CoreCover.coreDomain
        (WP.V5.Spectral.FunnelPingPongProof.sourceParabolicAtWaist s.val hp).val.group,
        χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1 := by
    rw [hχ s hs]
    exact (P ⟨s,hs⟩).markedExterior
  have hRead (s : ℝ≥0) (hs : s ∈ S) (hp : 0 < s.val) (a t : ℝ) :
      actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) (literalPositivePinchingPoint s.val hp a t) =
        physicalEndExteriorCutoff (-A) (-B) (-a) := by
    rw [hV s hs,hχ s hs]
    exact (P ⟨s,hs⟩).markedReadout a t
  have hMarkOff (s : ℝ≥0) (hs : s ∈ S) (q : OrbitSurface (sourceGroup s))
      (hq : q ∉ OrbitSurface.projection (sourceGroup s) '' V s) : χ s (Fin.last 2) q = 0 := by
    rw [hχ s hs]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hq
    rw [hV s hs]
    exact (P ⟨s,hs⟩).supportEnd (Fin.last 2) h
  obtain ⟨M,hM⟩ := hS.bddAbove
  obtain ⟨K,hK,hLift⟩ := exists_actual_retained_lifts_of_complete_cutoffs S hS
    ⟨s₀,mem_of_mem_nhds hN⟩ θ χ hSq V A B e he hB hBA (by
      intro s hs i q hq
      rw [hχ s hs]
      exact (P ⟨s,hs⟩).ordinaryPlateaus i q hq) hRead
    (fun h => (hZero h).elim) hOut
  obtain ⟨T,hT,hTC,hTS,hTrace⟩ := exists_actual_moving_compact_core_trace s₀ S hN K hK w hw hwRef θ
    (fun s hs => by rw [hΘ s hs]; exact (P ⟨s,hs⟩).continuousCore) hLift (by
      intro L hL
      refine continuousOn_actual_core_square_of_complete_cutoffs S L hL M hM V θ χ ?_ hSq
        (1/4) e m he hem hm ?_ ?_ A B hB hBA hRead (fun h => (hZero h).elim) hMarkOff hOut
      · intro s hs
        rw [hχ s hs]
        exact (P ⟨s,hs⟩).continuousEnds (Fin.last 2)
      · intro i s hs y
        rw [hχ s hs]
        simpa only [actualPositiveGreenEndRegion, Fin.lastCases_castSucc] using
          (P ⟨s,hs⟩).ordinaryReadout i y
      · intro i s hs q hq
        rw [hχ s hs]
        apply image_eq_zero_of_notMem_tsupport
        intro h
        apply hq
        simpa only [actualPositiveGreenEndRegion, Fin.lastCases_castSucc] using
          (P ⟨s,hs⟩).supportEnd i.castSucc h) u hu
  exact ⟨T,hTS,hT,hTC,by simpa only [hΘ _ (hTS (Subtype.property _))] using hTrace⟩

end WP.V5.Spectral.SchulzeExact
