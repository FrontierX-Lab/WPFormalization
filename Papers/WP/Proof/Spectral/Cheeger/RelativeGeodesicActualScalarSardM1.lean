import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalFiniteCutNumericalEstimates

/-! Actual regular-value selection on the original finite-cut piece. -/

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

/-- The original M.1 numerical estimates with the scalar regular-value
step proved on the actual original piece. -/
theorem finiteCut_m1_of_original_tubes_and_level_components
    (hTube : NeatProperArcTube (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_original_local_geometry Δ hf F hs hd z hz scalarPlanarSard_actual hTube hLevels

end WP.Spectral.RelativeGeodesic
