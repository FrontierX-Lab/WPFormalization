import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNeatProperArcTube
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualScalarSardM1

/-! Regular-level decomposition supplies the remaining local input to the
original finite-cut Cheeger comparison. -/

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

/-- The original M.1 numerical estimates follow from the compact
regular-level decomposition on the same actual piece. -/
theorem finiteCut_m1_of_original_level_components
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz) :
    FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_original_tubes_and_level_components Δ hf F hs hd z hz
    (finiteCut_neatProperArcTube_actual Δ F hs hd z hz) hLevels

end WP.Spectral.RelativeGeodesic
