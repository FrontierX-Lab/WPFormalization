import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteAlgebra
import Mathlib.RingTheory.Nilpotent.Basic

/-! Reducedness of the original ordinary node descends through its actual
injective inclusion into the original pair of polynomial branches. -/
noncomputable section
namespace WP.Geometry.NodeReduced
open Polynomial
variable (K : Type*) [CommRing K] [IsDomain K]

theorem branchProduct_reduced : IsReduced (NodeBranchFinite.BranchProduct K) := inferInstance

theorem coordinateRing_reduced : IsReduced (NodeAlgebra.CoordinateRing K) := by
  let : IsReduced (NodeBranchFinite.BranchProduct K) := branchProduct_reduced K
  exact isReduced_of_injective (NodeBranchFinite.branchInclusion K)
    (NodeBranchFinite.branchInclusion_injective K)

theorem complexNode_reduced : IsReduced NodeAlgebra.ComplexNodeRing := coordinateRing_reduced ℂ
end WP.Geometry.NodeReduced
