import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechCoverRefinement

/-! Two original affine node presentations on the same affine ground
compare on their actual tensor-product common étale cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C D B E : Type}
  [CommRing R] [CommRing A] [CommRing C] [CommRing D] [CommRing B] [CommRing E]
  [Algebra R A] [Algebra R B] [Algebra R E] [Algebra A B] [Algebra A E]
  [IsScalarTower R A B] [IsScalarTower R A E]
  [Algebra.Etale A B] [Algebra.Etale A E] [Module.FaithfullyFlat A B] [Module.FaithfullyFlat A E]

section CommonRefinement

variable {T : Type} [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  [Algebra.Etale A T] [Module.FaithfullyFlat A T]
  [Algebra B T] [IsScalarTower A B T] [Module.FaithfullyFlat B T]
  [Algebra E T] [IsScalarTower A E T] [Module.FaithfullyFlat E T]

/-- Comparison after any indicated common faithfully flat affine refinement
gives an isomorphism on the literal original affine ground. -/
def actualEtaleNodeAdjunctionCechSheaf_compareCommonRefinement
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D E) :
    actualEtaleNodeAdjunctionCechSheaf (A := A) l ≅ actualEtaleNodeAdjunctionCechSheaf (A := A) r :=
  actualEtaleNodeAdjunctionCechSheaf_coverRefinement (A := A) (T := T) l ≪≫
    actualEtaleNodeAdjunctionCechSheaf_sameCover
      (actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) l)
      (actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) r) ≪≫
    (actualEtaleNodeAdjunctionCechSheaf_coverRefinement (A := A) (T := T) r).symm

end CommonRefinement

/-- Any two such original node charts have the genuine tensor common
refinement, which identifies their lines on the same affine ground. -/
def actualEtaleNodeAdjunctionCechSheaf_compare
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D E) :
    actualEtaleNodeAdjunctionCechSheaf (A := A) l ≅ actualEtaleNodeAdjunctionCechSheaf (A := A) r := by
  let T := B ⊗[A] E
  letI : Algebra E T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A E T := Algebra.TensorProduct.right_isScalarTower
  letI : Algebra.Etale A T := Algebra.Etale.comp A B T
  letI : Module.FaithfullyFlat A T := Module.FaithfullyFlat.trans A B T
  let e : (E ⊗[A] B) ≃ₐ[E] T :=
    { Algebra.TensorProduct.comm A E B with
      commutes' := fun x => by
        change Algebra.TensorProduct.comm A E B (x ⊗ₜ[A] (1 : B)) = (1 : B) ⊗ₜ[A] x
        simp }
  letI : Module.FaithfullyFlat E T := Module.FaithfullyFlat.of_linearEquiv E (E ⊗[A] B) e.symm.toLinearEquiv
  exact actualEtaleNodeAdjunctionCechSheaf_compareCommonRefinement (A := A) (T := T) l r

end WP.AlgebraicGeometry.UniversalSmoothing
