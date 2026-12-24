import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalCoverRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalBaseChange

/-! The actual nodal chart comparison is compatible with further covers
and with restriction of the original affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C D B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
  [CommRing B] [CommRing T] [Algebra R A] [Algebra A B] [Algebra A T] [Algebra R B]
  [Algebra R T] [IsScalarTower R A B] [IsScalarTower R A T] [Algebra.Etale A B] [Algebra.Etale A T]

variable (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D B)

section Refinement

variable [Algebra B T] [IsScalarTower A B T] [Module.Flat A B] [Module.FaithfullyFlat B T]

/-- On literal invariant sections an actual chart change commutes with
refining the faithfully flat cover. -/
theorem actualEtaleNodeAdjunctionInvariant_sameCover_refinement :
    actualEtaleNodeAdjunctionInvariant_sameCover (A := A) l r ≪≫ₗ
      actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) r =
        actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) l ≪≫ₗ
          actualEtaleNodeAdjunctionInvariant_sameCover (A := A)
            (actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) l)
            (actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) r) := by
  let lT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) l
  let rT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) r
  let f := (IsScalarTower.toAlgHom A B T).restrictScalars R
  have hf : f.toRingHom.Etale := actualEtaleAlgHom_of_etale (IsScalarTower.toAlgHom A B T)
  have hUnit : algebraMap B T (l.frameUnit r : B) = (lT.frameUnit rT : T) :=
    congrArg Units.val (l.frameUnit_refine r f hf)
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change algebraMap B T ((x : B) * (l.frameUnit r : B)) =
    algebraMap B T (x : B) * (lT.frameUnit rT : T)
  rw [map_mul, hUnit]

end Refinement

/-- On literal invariant sections an actual chart change commutes with
étale scalar restriction of the original affine ground. -/
theorem actualEtaleNodeAdjunctionInvariant_sameCover_baseChange :
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
      (actualEtaleNodeAdjunctionInvariant_sameCover (A := A) l r) ≪≫ₗ
        actualEtaleNodeAdjunctionInvariant_baseChange (A := A) (T := T) r =
          actualEtaleNodeAdjunctionInvariant_baseChange (A := A) (T := T) l ≪≫ₗ
            actualEtaleNodeAdjunctionInvariant_sameCover (A := T)
              (actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) l)
              (actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) r) := by
  let lT := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) l
  let rT := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) r
  let f : B →ₐ[A] T ⊗[A] B := Algebra.TensorProduct.includeRight (R := A)
  let : Algebra.Etale A (T ⊗[A] B) := Algebra.Etale.comp A T (T ⊗[A] B)
  have hUnit : (1 : T) ⊗ₜ[A] (l.frameUnit r : B) = (lT.frameUnit rT : T ⊗[A] B) :=
    congrArg Units.val (l.frameUnit_refine r (f.restrictScalars R) (actualEtaleAlgHom_of_etale f))
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro t x
  apply Subtype.ext
  change t ⊗ₜ[A] ((x : B) * (l.frameUnit r : B)) =
    (t ⊗ₜ[A] (x : B)) * (lT.frameUnit rT : T ⊗[A] B)
  rw [← hUnit, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end WP.AlgebraicGeometry.UniversalSmoothing
