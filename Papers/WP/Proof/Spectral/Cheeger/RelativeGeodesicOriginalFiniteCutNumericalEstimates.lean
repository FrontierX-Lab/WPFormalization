import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualClosedCutSignedTransport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNumericalStraightening

/-! The original finite-cut straightening estimates use the actual
signed transport and arclength of the original curves. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.Classical

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The original M.2 straightening bounds on the actual finite-cut
piece, including its signed area and length conclusions. -/
theorem finiteCut_straightening_actual :
    FiniteCutStraightening Δ hf F hs hd z hz :=
  finiteCut_straightening_of_actual_arclength_and_signed_transport Δ hf F hs hd z hz
    (signedCutTransport_actual ((imageDomain_closed (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)).measurableSet))

/-- The original M.1 cut-closing route after the actual numerical
straightening estimates. -/
theorem finiteCut_m1_of_original_local_geometry
    (hSard : ScalarPlanarSard) (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_actual_arclength_and_terminal_isotopy Δ hf F hs hd z hz hSard hTube hLevels
    (signedCutTransport_actual ((imageDomain_closed (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)).measurableSet))

end WP.Spectral.RelativeGeodesic
