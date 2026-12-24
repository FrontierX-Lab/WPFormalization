import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionFundamentalDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeCechCoverRefinement

/-! The actual relative fundamental differential is preserved through
faithfully flat refinement of the original affine node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open CategoryTheory TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]
  [Algebra A T] [Algebra R T] [IsScalarTower R A T] [Algebra.Etale A T]
  [Algebra B T] [IsScalarTower A B T] [Module.Flat A B] [Module.FaithfullyFlat B T]

variable (c : ActualAffineRelativeNodeChartMaps R C B)

private abbrev cT := actualEtaleNodeAdjunction_refinedChart (A := A) (T := T) c
private abbrev nodeInvariant (Q : Type) [CommRing Q] [Algebra A Q] [Algebra R Q]
    [IsScalarTower R A Q] [Algebra.Etale A Q] (h : ActualAffineRelativeNodeChartMaps R C Q) :=
  LinearMap.ker (affineCechInvariantDifference (actualEtaleNodeAdjunctionCechUnit (A := A) h))

/-- The literal invariant modules of the original node chart and its
actual refinement are isomorphic over the same ground. -/
def actualEtaleNodeAdjunctionInvariant_coverRefinement :
    nodeInvariant (A := A) B c ≃ₗ[A] nodeInvariant (A := A) T (cT (A := A) (T := T) c) := by
  let v := actualEtaleNodeAdjunctionCechUnit (A := A) c
  let f : B →ₐ[A] T := IsScalarTower.toAlgHom A B T
  have hu : Units.map (Algebra.TensorProduct.map f f).toMonoidHom v =
      actualEtaleNodeAdjunctionCechUnit (A := A) (cT (A := A) (T := T) c) :=
    actualEtaleNodeAdjunctionCechUnit_refinement c f
  exact affineCechInvariantKernel_coverRefinement (T := T) v (actualEtaleNodeAdjunctionCechUnit_diag c) ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg (fun u => LinearMap.ker (affineCechInvariantDifference u)) hu)

/-- On original coefficient sections the cover comparison is its actual
scalar map. -/
theorem actualEtaleNodeAdjunctionInvariant_coverRefinement_apply (ω : nodeInvariant (A := A) B c) :
    (actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) c ω : T) =
      algebraMap B T (ω : B) := rfl

/-- The actual common-cover comparison carries the original relative
differential, before any choice of a Zariski frame. -/
theorem actualEtaleNodeAdjunctionInvariant_coverRefinement_fundamental (ω : Ω[A⁄R]) :
    actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) c
      (actualEtaleNodeAdjunctionFundamental_invariant c ω) =
        actualEtaleNodeAdjunctionFundamental_invariant (cT (A := A) (T := T) c) ω := by
  let e := actualEtaleNodeAdjunctionInvariant_coverRefinement (A := A) (T := T) c
  let d := cT (A := A) (T := T) c
  have h : e.toLinearMap.comp (actualEtaleNodeAdjunctionFundamental_invariant (A := A) c) =
      actualEtaleNodeAdjunctionFundamental_invariant (A := A) d := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change (e (actualEtaleNodeAdjunctionFundamental_invariant c (KaehlerDifferential.D R A a)) : T) =
      (actualEtaleNodeAdjunctionFundamental_invariant d (KaehlerDifferential.D R A a) : T)
    rw [actualEtaleNodeAdjunctionInvariant_coverRefinement_apply]
    change algebraMap B T (actualAffineNodeDifferentialFrame c
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B)
        ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a))) =
      actualAffineNodeDifferentialFrame d ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T)
        ((1 : T) ⊗ₜ[A] KaehlerDifferential.D R A a))
    have hk {Q : Type} [CommRing Q] [Algebra A Q] [Algebra R Q] [IsScalarTower R A Q]
        [Algebra.Etale A Q] :
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A Q)
          ((1 : Q) ⊗ₜ[A] KaehlerDifferential.D R A a) =
            KaehlerDifferential.D R Q (algebraMap A Q a) := by
      apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A Q).symm.injective
      rw [LinearEquiv.symm_apply_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    rw [hk, hk, IsScalarTower.algebraMap_apply A B T]
    let f := (IsScalarTower.toAlgHom A B T).restrictScalars R
    have hf : f.toRingHom.Etale := actualEtaleAlgHom_of_etale (IsScalarTower.toAlgHom A B T)
    exact (actualAffineNodeDifferentialFrame_refine_D c f hf (algebraMap A B a)).symm
  exact DFunLike.congr_fun h ω

end WP.AlgebraicGeometry.UniversalSmoothing
