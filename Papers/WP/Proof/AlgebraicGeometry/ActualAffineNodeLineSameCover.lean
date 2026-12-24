import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechChartChange

/-! Actual relative node lines from two native charts on the same
faithfully flat affine cover agree on the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C D B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]

/-- The actual node frame comparison descends to an isomorphism on the
original affine ground, along the same actual faithfully flat cover. -/
def actualEtaleNodeAdjunctionCechSheaf_sameCover
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D B) :
    actualEtaleNodeAdjunctionCechSheaf (A := A) l ≅ actualEtaleNodeAdjunctionCechSheaf (A := A) r := by
  let U := actualEtaleNodeAdjunctionCechUnit (A := A) l
  let V := actualEtaleNodeAdjunctionCechUnit (A := A) r
  let v := l.frameUnit r
  have h : (U : B ⊗[A] B) * ((1 : B) ⊗ₜ[A] (v : B)) =
      ((v : B) ⊗ₜ[A] (1 : B)) * (V : B ⊗[A] B) :=
    (actualEtaleNodeAdjunctionCechUnit_chartChange (A := A) l r).symm
  exact (tilde.functor (CommRingCat.of A)).mapIso (recoveredAffineLineOfCechUnit_changeFrame U V
    (actualEtaleNodeAdjunctionCechUnit_diag l) (actualEtaleNodeAdjunctionCechUnit_cocycle l)
    (actualEtaleNodeAdjunctionCechUnit_diag r) (actualEtaleNodeAdjunctionCechUnit_cocycle r) v h)

end WP.AlgebraicGeometry.UniversalSmoothing
