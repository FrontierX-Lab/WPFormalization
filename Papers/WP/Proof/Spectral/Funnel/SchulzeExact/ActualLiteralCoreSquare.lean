import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMovingCoreInterior
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMovingCoreExterior
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCompactPartitionContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedCoreCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralOrdinaryCutoffPeriodization

/-! The actual compact localizer is jointly continuous on each
physical compact lift while the retained core and its end change. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Task2.CriticalMoving WP.V5.Local.CoreCover
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.PrimitiveBlocks

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- A fixed set of ordinary cutoff depths and one marked signed area
profile determine the compact squared multiplier through the original
moving core boundary. -/
theorem continuousOn_actual_literal_core_square
    (S : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K)
    (C V : ℝ≥0 → Set ℍ)
    (hC : ∀ s ∈ S, C s = coreDomain (literalEffectiveCoreGroup s))
    (hInv : ∀ s ∈ S, Invariant (sourceGroup s) (C s))
    (hExterior : ∀ s ∈ S, ∀ x : ℍ, (s,x) ∈ literalMovingExterior ↔ x ∉ C s)
    (θ : ∀ s : ℝ≥0, OrbitSurface (sourceGroup s) → ℝ)
    (χ : (s : ℝ≥0) → Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (hChi : ∀ s ∈ S, Continuous (χ s (Fin.last 2)))
    (hSqu : ∀ s ∈ S, ∀ q, θ s q ^ 2 + ∑ i, χ s i q ^ 2 = 1)
    (d e m : ℝ) (he : 0 < e) (hem : e < m) (hmd : m < d)
    (hOrd : ∀ (i : Fin 2) s, s ∈ S → ∀ y : ℍ,
      actualGreenEndCutoffLift (displacementRegion (originalOrdinaryCuspPrimitive s i).val d)
        (χ s i.castSucc) (originalOrdinaryCuspFrame s i • y) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im)
    (hOrdOff : ∀ (i : Fin 2) s, s ∈ S → ∀ q ∉ OrbitSurface.projection (sourceGroup s) ''
      displacementRegion (originalOrdinaryCuspPrimitive s i).val d, χ s i.castSucc q = 0)
    (A B D : ℝ) (hD : 0 ≤ D)
    (hMarked : ∀ s ∈ S, ∀ x ∈ C s, x ∈ V s →
      χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) =
        physicalEndExteriorCutoff (-A) (-B)
          (-(literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x)))))
    (hMarkOffLift : ∀ s ∈ S, ∀ x ∈ C s, x ∉ V s →
      physicalEndExteriorCutoff (-A) (-B)
        (-(literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x)))) = 0)
    (hBand : ∀ s ∈ S, ∀ x ∈ C s,
      physicalEndExteriorCutoff (-A) (-B)
        (-(literalMarkedAreaOfDisplacement s (dist x (literalPinchingMarkedWord s • x)))) ≠ 0 →
      dist x (literalPinchingMarkedWord s • x) ≤ D)
    (hMarkOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) '' V s,
      χ s (Fin.last 2) q = 0)
    (hExteriorPlateau : ∀ s ∈ S, ∀ x ∉ C s,
      χ s (Fin.last 2) (OrbitSurface.projection (sourceGroup s) x) = 1) :
    ContinuousOn (fun p : ℝ≥0 × ℍ => (θ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
      (S ×ˢ K) := by
  let U : Set (ℝ≥0 × ℍ) := {p | p.2 ∈ interior (coreDomain (literalEffectiveCoreGroup p.1))}
  let V₀ := literalMovingExterior
  have hWord (s : ℝ≥0) : wordMatrix (s : ℝ) (markedUnitBlock true) =
      literalPinchingMarkedWord s := by
    let w := 2 * Real.cosh ((s : ℝ) / 4)
    change sourceHom w (markedUnitBlock true) = parabolicA w * parabolicB w
    rw [markedUnitBlock,blockElement,map_mul,map_zpow,map_zpow]
    simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,Bool.false_eq_true,
      ite_true,ite_false,zpow_one]
  obtain ⟨M,hM,hM₀,hMRead⟩ := exists_literal_marked_squared_cutoff_continuation S K hK
    (markedUnitBlock true) C V (fun s => χ s (Fin.last 2)) A B D hD hInv
    (by simpa only [hWord] using hMarked)
    (by simpa only [hWord] using hMarkOffLift)
    (by simpa only [hWord] using hBand) hMarkOff
  let F : Fin 3 → ℝ≥0 × ℍ → ℝ := Fin.lastCases M
    (fun i p => χ p.1 i.castSucc (OrbitSurface.projection (sourceGroup p.1) p.2)^2)
  have hRead (p : ℝ≥0 × ℍ) (hp : p ∈ S ×ˢ K) (hV : p ∉ V₀) :
      F (Fin.last 2) p = χ p.1 (Fin.last 2) (OrbitSurface.projection (sourceGroup p.1) p.2)^2 := by
    simp only [F,Fin.lastCases_last]
    exact hMRead p.1 hp.1 p.2 (not_not.mp ((hExterior p.1 hp.1 p.2).not.mp hV))
  refine continuousOn_literal_compact_partition_square S K U V₀ isOpen_literal_moving_core_interior
    isOpen_literalMovingExterior θ χ F ?_ hSqu ?_ ?_ hRead ?_ ?_ ?_
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [F,Fin.lastCases_last]
      exact hM.mono (Set.prod_mono (subset_univ _) Subset.rfl)
    · simp only [F,Fin.lastCases_castSucc]
      exact continuousOn_literal_ordinary_squared_cutoff S K hK j (fun s => χ s j.castSucc)
        d e m he hem hmd (hOrd j) (hOrdOff j)
  · intro i p hp
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [F,Fin.lastCases_last]
      exact hM₀ p
    · simp only [F,Fin.lastCases_castSucc]
      exact sq_nonneg _
  · intro i p hp
    simp only [F,Fin.lastCases_castSucc]
  · intro p hp hU hV
    have hx := interior_subset hU
    rw [← hC p.1 hp.1] at hx
    exact (hExterior p.1 hp.1 p.2).mp hV hx
  · intro p hp hV
    let q := OrbitSurface.projection (sourceGroup p.1) p.2
    have hPlateau := hExteriorPlateau p.1 hp.1 p.2 ((hExterior p.1 hp.1 p.2).mp hV)
    have hBound := Finset.single_le_sum (f := fun i => χ p.1 i q ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (Fin.last 2))
    change χ p.1 (Fin.last 2) q = 1 at hPlateau
    rw [hPlateau,one_pow] at hBound
    nlinarith only [hSqu p.1 hp.1 q,hBound,sq_nonneg (θ p.1 q)]
  · intro p hp hU hV
    have hx : p.2 ∉ interior (C p.1) := by rwa [hC p.1 hp.1]
    rw [hRead p hp hV,actual_marked_cutoff_one_at_core_wall p.1 (C p.1) (χ p.1 (Fin.last 2))
      (hChi p.1 hp.1) (hExteriorPlateau p.1 hp.1) p.2 hx,one_pow]

end WP.V5.Spectral.SchulzeExact
