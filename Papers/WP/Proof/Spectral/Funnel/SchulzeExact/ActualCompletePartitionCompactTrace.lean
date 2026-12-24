import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCutoffRetained
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingCompactCoreTrace

/-! The common original physical partition gives the complete compact
trace on a genuine waist neighborhood, including the zero endpoint. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped NNReal MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.ModelZeta
open WP.V5.Local.CoreCover WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.UniformCusps

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- A single choice of the actual physical cutoffs supplies both the
original compact area and the reduced analytic trace. -/
theorem exists_actual_complete_partition_compact_trace
    (s₀ : ℝ≥0) (S : Set ℝ≥0) (hS : IsCompact S) (hN : S ∈ 𝓝 s₀)
    (w : ℝ) (hw : 1 < w) (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (θ : ∀ s : ℝ≥0, OrbitSurface (sourceGroup s) → ℝ)
    (χ : (s : ℝ≥0) → Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (V : ℝ≥0 → Set ℍ)
    (hθ : ∀ s ∈ S, Continuous (θ s))
    (hχ : ∀ s ∈ S, Continuous (χ s (Fin.last 2)))
    (hSq : ∀ s ∈ S, ∀ q, θ s q ^ 2 + ∑ j, χ s j q ^ 2 = 1)
    (A B d e m : ℝ) (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hmd : m < d)
    (hPlateau : ∀ s ∈ S, ∀ i : Fin 2, ∀ q ∈ cuspClassRegionAt (sourceGroup s) e
      (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (originalOrdinaryCuspPrimitive s i)),
      χ s i.castSucc q = 1)
    (hOrd : ∀ (i : Fin 2) s, s ∈ S → ∀ y : ℍ,
      actualGreenEndCutoffLift (displacementRegion (originalOrdinaryCuspPrimitive s i).val d)
        (χ s i.castSucc) (originalOrdinaryCuspFrame s i • y) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im)
    (hOrdOff : ∀ (i : Fin 2) s, s ∈ S → ∀ q ∉ OrbitSurface.projection (sourceGroup s) ''
      displacementRegion (originalOrdinaryCuspPrimitive s i).val d, χ s i.castSucc q = 0)
    (hMarkPositive : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ a t : ℝ,
      actualGreenEndCutoffLift (V s) (χ s (Fin.last 2)) (literalPositivePinchingPoint s.val hs a t) =
        physicalEndExteriorCutoff (-A) (-B) (-a))
    (hMarkZero : 0 ∈ S → ∀ a t : ℝ, ∀ ha : 0 < a,
      actualGreenEndCutoffLift (V 0) (χ 0 (Fin.last 2))
        (literalPinchingWorldPoint 0 a t le_rfl ha) = physicalEndExteriorCutoff (-A) (-B) (-a))
    (hMarkOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' V s,
      χ s (Fin.last 2) q = 0)
    (hExt : ∀ s ∈ S, ∀ hs : 0 < s.val, ∀ x ∉
      coreDomain (sourceParabolicAtWaist s.val hs).val.group,
      χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    ∃ T : Set ℝ≥0, T ∈ 𝓝 s₀ ∧ IsCompact T ∧ T ⊆ S ∧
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
  obtain ⟨M,hM⟩ := hS.bddAbove
  obtain ⟨K,hK,hLift⟩ := exists_actual_retained_lifts_of_complete_cutoffs S hS
    ⟨s₀,mem_of_mem_nhds hN⟩ θ χ hSq V A B e he hB hBA hPlateau hMarkPositive hMarkZero hExt
  exact exists_actual_moving_compact_core_trace s₀ S hN K hK w hw hwRef θ hθ hLift
    (fun L hL => continuousOn_actual_core_square_of_complete_cutoffs S L hL M (fun _ hs => hM hs)
      V θ χ hχ hSq d e m he hem hmd hOrd hOrdOff A B hB hBA hMarkPositive hMarkZero
      hMarkOff hExt) u hu

end WP.V5.Spectral.SchulzeExact
