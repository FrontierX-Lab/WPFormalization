import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeDifferentialResolution
import Papers.WP.Proof.AlgebraicGeometry.TwoGeneratorCotangentResolutionComparison

/-! On a common actual étale overlap, the original fundamental
differential identifies the two native nodal adjunction lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {B : Type} [CommRing B]

private def wedgeLinear (v : Fin 2 → B) : (Fin 2 → B) →ₗ[B] B :=
  (LinearMap.proj (R := B) (φ := fun _ : Fin 2 => B) 0).smulRight (v 1) -
    (LinearMap.proj (R := B) (φ := fun _ : Fin 2 => B) 1).smulRight (v 0)

private theorem wedgeLinear_apply (v z : Fin 2 → B) : wedgeLinear v z = rankTwoWedge z v := rfl

variable (C : Type) [CommRing C] (a : C)

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
private abbrev E (C : Type) [CommRing C] (a : C) := actualUniversalNodeNativeAdjunction C a

local instance etaleNodeComparisonRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

variable (B) [hAB : Algebra (A C a) B] [Algebra C B]
    [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]

/-- The genuine node's fundamental map is exactly the wedge with the
ordered relation vector in its actual étale free resolution. -/
theorem actualEtaleNodeFundamentalDifferential_wedge (z : Fin 2 → B) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    actualEtaleNodeFundamentalDifferential C a B (actualEtaleNodeDifferentialProjection C a B z) =
      actualEtaleNodeAdjunctionFrame C a B (rankTwoWedge z (actualEtaleNodeDifferentialRelation C a B)) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let W := wedgeLinear (actualEtaleNodeDifferentialRelation C a B)
  let f := actualEtaleNodeFundamentalDifferential C a B
  let p := actualEtaleNodeDifferentialProjection C a B
  let e := actualEtaleNodeAdjunctionFrame C a B
  suffices h : f.comp p = e.toLinearMap.comp W from DFunLike.congr_fun h z
  apply (Pi.basisFun B (Fin 2)).ext
  intro i
  change f (p (Pi.basisFun B (Fin 2) i)) =
    e (rankTwoWedge (Pi.basisFun B (Fin 2) i) (actualEtaleNodeDifferentialRelation C a B))
  change f (actualEtaleNodeDifferentialProjection C a B (Pi.basisFun B (Fin 2) i)) = _
  rw [actualEtaleNodeDifferentialProjection_basis]
  have hW : rankTwoWedge (Pi.basisFun B (Fin 2) i) (actualEtaleNodeDifferentialRelation C a B) =
      ![hAB.algebraMap (actualNodeOrderedCoordinate C a 0), -hAB.algebraMap (actualNodeOrderedCoordinate C a 1)] i := by
    fin_cases i <;> simp [rankTwoWedge, Pi.basisFun_apply, actualEtaleNodeDifferentialRelation]
  rw [hW]
  fin_cases i
  · change f (D C B (hAB.algebraMap (actualNodeOrderedCoordinate C a 0))) =
      actualEtaleNodeAdjunctionFrame C a B (hAB.algebraMap (actualNodeOrderedCoordinate C a 0))
    rw [actualEtaleNodeAdjunctionFrame_algebraMap, actualNodeOrderedCoordinate_zero]
    exact (actualEtaleNodeFundamentalDifferential_coordinates C a B).1
  · change f (D C B (hAB.algebraMap (actualNodeOrderedCoordinate C a 1))) =
      actualEtaleNodeAdjunctionFrame C a B (-hAB.algebraMap (actualNodeOrderedCoordinate C a 1))
    rw [← map_neg, actualEtaleNodeAdjunctionFrame_algebraMap, actualNodeOrderedCoordinate_one]
    exact (actualEtaleNodeFundamentalDifferential_coordinates C a B).2

end WP.AlgebraicGeometry.UniversalSmoothing
