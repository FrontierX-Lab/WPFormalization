import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalNormalized

/-! Group genuine orbital integrals by the labels of the marked boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


def destinationFibre (j : {j : Fin S.n // j ≠ i}) :=
  ∑' v : {v // targetLabel hS hd i σ v = j}, destinationMass hS hd i σ v.val

def interiorMass :=
  (2 : ℝ≥0∞)⁻¹ * ∑' v, returnMass hS hd i σ v

theorem actualWP_grouped :
    actualWPModuliMeasure S.g S.n S.L Set.univ =
      (∑' j, destinationFibre hS hd i σ j) + interiorMass hS hd i σ := by
  rw [actualWP_orbit_partition hS hd i σ,
    ← (Equiv.sigmaFiberEquiv (targetLabel hS hd i σ)).tsum_eq,ENNReal.tsum_sigma']
  rfl

theorem actualWP_grouped_equiv {J : Type} [Fintype J] (B : J ≃ {j : Fin S.n // j ≠ i}) :
    actualWPModuliMeasure S.g S.n S.L Set.univ =
      (∑ j, destinationFibre hS hd i σ (B j)) + interiorMass hS hd i σ := by
  rw [actualWP_grouped hS hd i σ,← B.tsum_eq,tsum_fintype]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
