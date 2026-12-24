import Papers.WP.Proof.Geometry.CompactConvexFundamentalDisk
import Math.Topology.RationalHomologyHomotopyEquiv
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.PathConnected

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set CategoryTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.RationalHomology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- The original compact convex quotient is path connected, through the actual
closed disk and the unchanged fundamental projection. -/
theorem pathConnectedSpace_compactConvexQuotient (hInv : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) : PathConnectedSpace (Space Γ C) := by
  obtain ⟨e, _, _⟩ := exists_fundamental_disk_homeomorph Γ C o hInv hconv ho hQ
  let : PathConnectedSpace (Metric.closedBall (0 : Fin 2 → ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Fin 2 → ℝ) 1).isPathConnected ⟨0, by simp⟩)
  let : PathConnectedSpace (fundamentalDomain Γ C o) := e.pathConnectedSpace
  exact (fundamentalProjection_surjective Γ C o hInv).pathConnectedSpace
    (continuous_fundamentalProjection Γ C o)

/-- The isomorphism is the original rational singular augmentation on the same Q. -/
def compactConvexRationalH0Iso (hInv : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) : group (Space Γ C) 0 ≅ ModuleCat.of ℚ ℚ := by
  let : PathConnectedSpace (Space Γ C) :=
    pathConnectedSpace_compactConvexQuotient Γ C o hInv hconv ho hQ
  exact asIso ((TopCat.of (Space Γ C)).singularHomology₀ε (ModuleCat.of ℚ ℚ))

@[simp] theorem compactConvexRationalH0Iso_hom (hInv : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) :
    (compactConvexRationalH0Iso Γ C o hInv hconv ho hQ).hom =
      (TopCat.of (Space Γ C)).singularHomology₀ε (ModuleCat.of ℚ ℚ) := rfl

theorem finrank_compactConvexRationalH0 (hInv : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) : Module.finrank ℚ (group (Space Γ C) 0) = 1 := by
  rw [(compactConvexRationalH0Iso Γ C o hInv hconv ho hQ).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℚ

end WP.Geometry.HyperbolicModel.ConvexDomain
