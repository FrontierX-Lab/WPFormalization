import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalCoverRefinement

/-! Two actual relative node lines on a common affine ground compare
through their exact fundamental differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C D B E : Type}
  [CommRing R] [CommRing A] [CommRing C] [CommRing D] [CommRing B] [CommRing E]
  [Algebra R A] [Algebra R B] [Algebra R E] [Algebra A B] [Algebra A E]
  [IsScalarTower R A B] [IsScalarTower R A E]
  [Algebra.Etale A B] [Algebra.Etale A E] [Module.FaithfullyFlat A B] [Module.FaithfullyFlat A E]

private abbrev Invariant (P Q : Type) [CommRing P] [CommRing Q]
    [Algebra R Q] [Algebra A Q] [IsScalarTower R A Q] [Algebra.Etale A Q]
    (c : ActualAffineRelativeNodeChartMaps R P Q) :=
  LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) c))

section CommonRefinement

variable {T : Type} [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  [Algebra.Etale A T]
  [Algebra B T] [IsScalarTower A B T] [Module.FaithfullyFlat B T]
  [Algebra E T] [IsScalarTower A E T] [Module.FaithfullyFlat E T]

/-- The actual common affine cover compares the two literal invariants,
preserving the original fundamental differential. -/
def actualEtaleNodeAdjunctionInvariant_compareCommonRefinement
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D E) :
    {e : Invariant (A := A) C B l ≃ₗ[A] Invariant (A := A) D E r //
      e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_invariant (A := A) l) =
        actualEtaleNodeAdjunctionFundamental_invariant (A := A) r} := by
  let lT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) l
  let rT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) r
  let eL := actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) l
  let eR := actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) r
  let eT := actualEtaleNodeAdjunctionInvariant_sameCover (A := A) lT rT
  refine ⟨eL ≪≫ₗ eT ≪≫ₗ eR.symm, ?_⟩
  apply LinearMap.ext
  intro ω
  apply eR.injective
  change eR (eR.symm (eT (eL (actualEtaleNodeAdjunctionFundamental_invariant l ω)))) =
    eR (actualEtaleNodeAdjunctionFundamental_invariant r ω)
  rw [LinearEquiv.apply_symm_apply,
    show eL (actualEtaleNodeAdjunctionFundamental_invariant l ω) =
        actualEtaleNodeAdjunctionFundamental_invariant lT ω from
      actualEtaleNodeAdjunctionInvariant_coverRefinement_fundamental l ω,
    show eR (actualEtaleNodeAdjunctionFundamental_invariant r ω) =
        actualEtaleNodeAdjunctionFundamental_invariant rT ω from
      actualEtaleNodeAdjunctionInvariant_coverRefinement_fundamental r ω]
  exact actualEtaleNodeAdjunctionInvariant_sameCover_fundamental lT rT ω

end CommonRefinement

/-- The literal tensor-product common refinement compares the two actual
node invariants on their same original affine ground. -/
def actualEtaleNodeAdjunctionInvariant_compare
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D E) :
    {e : Invariant (A := A) C B l ≃ₗ[A] Invariant (A := A) D E r //
      e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_invariant (A := A) l) =
        actualEtaleNodeAdjunctionFundamental_invariant (A := A) r} := by
  let T := B ⊗[A] E
  letI : Algebra E T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A E T := Algebra.TensorProduct.right_isScalarTower
  letI : Algebra.Etale A T := Algebra.Etale.comp A B T
  let e : (E ⊗[A] B) ≃ₐ[E] T :=
    { Algebra.TensorProduct.comm A E B with
      commutes' := fun x => by
        change Algebra.TensorProduct.comm A E B (x ⊗ₜ[A] (1 : B)) = (1 : B) ⊗ₜ[A] x
        simp }
  letI : Module.FaithfullyFlat E T := Module.FaithfullyFlat.of_linearEquiv E (E ⊗[A] B) e.symm.toLinearEquiv
  exact actualEtaleNodeAdjunctionInvariant_compareCommonRefinement (A := A) (T := T) l r

end WP.AlgebraicGeometry.UniversalSmoothing
