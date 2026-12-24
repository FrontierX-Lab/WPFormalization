import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletion

/-! The actual pinched point is the conductor maximal ideal, with its original
local ring and its original completed local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)

private abbrev R := f.equalizer g

/-- The actual evaluation of a pinched function at its single original common residue. -/
def actualPinchOriginResidue : R f g →ₐ[K] K := f.comp (R f g).val

/-- The conductor ideal in the actual affine pinching algebra. -/
def actualPinchOriginIdeal : Ideal (R f g) :=
  (RingHom.ker f.toRingHom ⊓ RingHom.ker g.toRingHom).comap (algebraMap (R f g) B)

theorem actualPinchOriginIdeal_eq_ker :
    actualPinchOriginIdeal f g = RingHom.ker (actualPinchOriginResidue f g).toRingHom := by
  ext x
  change (f x.val = 0 ∧ g x.val = 0) ↔ f x.val = 0
  exact ⟨And.left, fun h => ⟨h, x.property.symm.trans h⟩⟩

instance actualPinchOriginIdeal_isMaximal : (actualPinchOriginIdeal f g).IsMaximal := by
  rw [actualPinchOriginIdeal_eq_ker]
  apply RingHom.ker_isMaximal_of_surjective
  intro z
  refine ⟨algebraMap K (R f g) z, ?_⟩
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.algebraMap_self,
    RingHom.id_apply] using (actualPinchOriginResidue f g).commutes z

/-- The actual local ring of the common point of the original pinching algebra. -/
abbrev actualPinchOriginLocalRing := Localization.AtPrime (actualPinchOriginIdeal f g)

/-- The genuine conductor completion is identified by the canonical localization map
with the completion of the original pinched local ring. -/
def actualPinchOriginLocalizationCompletionIso :
    AdicCompletion (actualPinchOriginIdeal f g) (R f g) ≃+*
      AdicCompletion (maximalIdeal (actualPinchOriginLocalRing f g))
        (actualPinchOriginLocalRing f g) :=
  actualAdicLocalizationCompletionIso (actualPinchOriginIdeal f g) (actualPinchOriginLocalRing f g)

end WP.AlgebraicGeometry
