import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelCoverRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeLineSameCover

/-! The same actual affine node line is independent of faithfully flat
refinement of the original étale cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry Algebra.TensorProduct CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry

section Coefficients

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra B T]
  [Algebra A T] [IsScalarTower A B T] [Module.FaithfullyFlat A B] [Module.FaithfullyFlat B T]
  [Module.FaithfullyFlat A T]

private abbrev liftMap : B →ₐ[A] T := IsScalarTower.toAlgHom A B T

/-- The actual recovered affine module is unchanged through a further
faithfully flat refinement of the cover. -/
def recoveredAffineLineOfCechUnit_coverRefinement
    (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B)) :
    let f : B →ₐ[A] T := liftMap
    let uT := Units.map (Algebra.TensorProduct.map f f).toMonoidHom u
    ∀ (hdiagT : affineLineCechDiagonal (uT : T ⊗[A] T) = 1)
      (htripleT : affineLineCech₁₂ (uT : T ⊗[A] T) * affineLineCech₂₃ (uT : T ⊗[A] T) =
        affineLineCech₁₃ (uT : T ⊗[A] T)),
      recoveredAffineLineOfCechUnit u hdiag htriple ≃ₗ[A]
        recoveredAffineLineOfCechUnit uT hdiagT htripleT := by
  intro f uT hdiagT htripleT
  exact recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple ≪≫ₗ
    affineCechInvariantKernel_coverRefinement u hdiag ≪≫ₗ
    (recoveredAffineLineOfCechUnit_invariantKernel uT hdiagT htripleT).symm

end Coefficients

namespace UniversalSmoothing

variable {R A C B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]
  [Algebra A T] [Algebra R T] [IsScalarTower R A T] [Algebra.Etale A T]
  [Algebra B T] [IsScalarTower A B T]

/-- The actual affine node diagram pulled along the given affine cover refinement. -/
def actualEtaleNodeAdjunction_refinedChart (c : ActualAffineRelativeNodeChartMaps R C B) :
    ActualAffineRelativeNodeChartMaps R C T :=
  c.refine ((liftMap (A := A) (B := B) (T := T)).restrictScalars R)
    (actualEtaleAlgHom_of_etale (liftMap (A := A) (B := B) (T := T)))

variable [Module.FaithfullyFlat A B] [Module.FaithfullyFlat B T] [Module.FaithfullyFlat A T]

/-- The original affine node sheaf agrees on the base after any actual
faithfully flat refinement of its étale diagram. -/
def actualEtaleNodeAdjunctionCechSheaf_coverRefinement (c : ActualAffineRelativeNodeChartMaps R C B) :
    actualEtaleNodeAdjunctionCechSheaf (A := A) c ≅
      actualEtaleNodeAdjunctionCechSheaf (A := A) (actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) c) := by
  let cT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) c
  let u := actualEtaleNodeAdjunctionCechUnit (A := A) c
  let uT := actualEtaleNodeAdjunctionCechUnit (A := A) cT
  let L := recoveredAffineLineOfCechUnit u (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c)
  let Lₜ := recoveredAffineLineOfCechUnit uT (actualEtaleNodeAdjunctionCechUnit_diag cT)
    (actualEtaleNodeAdjunctionCechUnit_cocycle cT)
  have h := recoveredAffineLineOfCechUnit_coverRefinement (T := T) u (actualEtaleNodeAdjunctionCechUnit_diag c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle c)
  dsimp only at h
  rw [actualEtaleNodeAdjunctionCechUnit_refinement c (liftMap (A := A) (B := B) (T := T))] at h
  let e : L ≃ₗ[A] Lₜ := h (actualEtaleNodeAdjunctionCechUnit_diag cT)
    (actualEtaleNodeAdjunctionCechUnit_cocycle cT)
  exact (tilde.functor (CommRingCat.of A)).mapIso e.toModuleIso

end UniversalSmoothing
end WP.AlgebraicGeometry
