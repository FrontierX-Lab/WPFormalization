import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreOldDomainPlacement
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspRelativeEndMatching
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy
import Papers.WP.Proof.Geometry.HyperbolicFreeLoops

/-! The parabolic old-frontier identification on the same monodromy
cover, before and after the actual funnel compression. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.SubsurfaceCandidate
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ)
local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ
local notation "S" => Space Γ C

/-- Compare the whole original old indexed boundary on the monodromy
cover with its single actual compressed position in the convex core.
A parabolic return is a power of that very old frontier circle. -/
theorem actual_old_frontier_lift_realizes_core_parabolic
    (hInv : Invariant Γ C) (hC : IsClosed C) (hConv : GeodesicallyConvex C)
    (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (o : ℍ) (ho : o ∈ interior C)
    (hFG : Γ.FG) (hNon : ¬ IsCyclic Γ)
    (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hFront : IsCompact (frontier (imageDomain Γ C)))
    (r : ℕ) (eQ : (Fin r × LoopCircle) ≃ₜ physicalBoundary Γ C)
    (U : Set Q) (hU : IsOpen U) (hReg : interior (closure U) = U)
    (hK : IsCompact (closure U)) [PathConnectedSpace (closure U)] (x : closure U)
    (hPi : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(closure U, Q)) x))
    (k : ℕ) (eU : (Fin k × LoopCircle) ≃ₜ frontier U)
    (b : Γ) (hb : b ≠ 1) (hPar : |Matrix.trace (b : SL(2, ℝ)).val| = 2) :
    ∃ (i : Fin k) (F : C(unitInterval, ℍ)) (a : Γ) (n : ℤ),
      (π ∘ F = (boundaryCircleLoop eU i).map) ∧ F 1 = (a : SL(2, ℝ)) • F 0 ∧ a ^ n = b := by
  let P := actualCoreOldDomainPlacement Γ C hInv hC hConv hGeo hB o ho U hU hReg hK x hPi
  let K := P.map '' closure U
  let EK := P.embedding.isEmbedding.homeomorphImage (closure U)
  let eK := P.frontierCoordinates Γ C eU
  let : PathConnectedSpace K := EK.surjective.pathConnectedSpace EK.continuous
  obtain ⟨i, F, a, n, hF, hEnd, hPower⟩ :=
    actual_relative_core_cusp_matches_old_frontier Γ C hInv hC hConv o ho hGeo hFG hNon
      hArea hFront r eQ K P.compact P.regular P.inside k eK (EK x) P.pi1_surjective b hb hPar
  let old := boundaryCircleLoop eU i
  let moved := WP.Topology.SimpleLoopPrimitive.mapLoop
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Q)) (boundaryCircleLoop eK i)
  let H := P.homotopy
  have hMove (t : unitInterval) : moved.map t = (P.map (old.map t)).val := rfl
  have hHom : old.FreelyHomotopic moved := by
    refine ⟨{
      toFun := fun p => H (p.1, old.map p.2)
      continuous_toFun := H.continuous_toFun.comp
        (continuous_fst.prodMk (old.map.continuous.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (old.map t)
      map_one_left := fun t => (H.apply_one (old.map t)).trans (hMove t).symm
      prop' := fun t => congrArg (fun y => H (t, y)) old.closed }⟩
  obtain ⟨G, hG, hEndG⟩ := exists_lift_of_freelyHomotopic Γ moved old
    (WP.Critical.ShortConfiguration.ClosedLoop.homotopy_symm hHom) F hF a hEnd
  exact ⟨i, G, a, n, hG, hEndG, hPower⟩

end WP.V5.Stage1.DenseCuspZero
