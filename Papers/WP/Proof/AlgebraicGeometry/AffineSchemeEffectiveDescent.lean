import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The affine scheme and its Cartesian recovery attached to the actual
invariant algebra of a normalized affine Čech datum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

universe u

variable {R S A : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  (D : Datum (R := R) (S := S) (A := A))

/-- The original affine base change. -/
abbrev affineBaseMap : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The affine spectrum of the actual invariant algebra over the original base. -/
def Datum.descendedProjection :
    Spec (CommRingCat.of D.toDescent.invariant) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R D.toDescent.invariant))

private def recoveredRingIso [Module.Flat R S] :
    CommRingCat.of A ≅ CommRingCat.of (S ⊗[R] D.toDescent.invariant) :=
  D.toDescent.effective.symm.toRingEquiv.toCommRingCatIso

/-- The actual affine datum is recovered on the literal Cartesian pullback
along the original affine base change. -/
def Datum.descendedPullbackIso [Module.Flat R S] :
    pullback (affineBaseMap (R := R) (S := S)) D.descendedProjection ≅ Spec (CommRingCat.of A) :=
  pullbackSpecIso R S D.toDescent.invariant ≪≫ Scheme.Spec.mapIso (recoveredRingIso D).op

/-- The recovery commutes with the literal projections to the original cover. -/
theorem Datum.descendedPullbackIso_over [Module.Flat R S] :
    D.descendedPullbackIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) =
      pullback.fst (affineBaseMap (R := R) (S := S)) D.descendedProjection := by
  have h : CommRingCat.ofHom (algebraMap S A) ≫ (recoveredRingIso D).hom =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    apply CommRingCat.hom_ext
    ext s
    exact D.toDescent.effective.symm.commutes s
  calc
    _ = (pullbackSpecIso R S D.toDescent.invariant).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap S A) ≫ (recoveredRingIso D).hom) := by
      rw [Spec.map_comp, ← Category.assoc]
      rfl
    _ = _ := by
      rw [h]
      exact pullbackSpecIso_hom_fst R S D.toDescent.invariant

/-- On the normalized affine overlap, the original scheme transition
and the canonical scalar exchange agree through the recovery morphism. -/
theorem Datum.descendedTransition_over [Module.Flat R S] :
    Spec.map (CommRingCat.ofHom D.transition.toRingHom) ≫
        Spec.map (CommRingCat.ofHom D.extendedRecovery.toRingHom) =
      Spec.map (CommRingCat.ofHom D.extendedRecovery.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (exchangeFirstTwo (R := R) (S := S)
          (A := D.toDescent.invariant)).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun z => D.extendedRecovery_commutes z)

end WP.AlgebraicGeometry.AffineDescent.AffineCech
