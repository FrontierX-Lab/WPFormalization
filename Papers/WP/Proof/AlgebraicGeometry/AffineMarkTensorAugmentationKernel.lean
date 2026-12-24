import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalBaseChange
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual affine marking ideal after taking the ordinary tensor product of the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Algebra TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The kernel of the literal pulled-back affine augmentation is exactly the
extended original marking ideal, for arbitrary affine change of base. -/
theorem affineMarkTensorAugmentation_ker (p : A →ₐ[R] R) :
    RingHom.ker (baseChangedAugmentation (T := B) p).toRingHom =
      (RingHom.ker p.toRingHom).map (Algebra.TensorProduct.includeRight (R := R) (A := B)) := by
  let I := RingHom.ker p.toRingHom
  let J := I.map (Algebra.TensorProduct.includeRight (R := R) (A := B))
  have hSurj : Function.Surjective p := fun r => ⟨algebraMap R A r, p.commutes r⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := p) hSurj
  let c : ((B ⊗[R] A) ⧸ J) ≃ₐ[B] B :=
    (Algebra.TensorProduct.tensorQuotientEquiv (R := R) B A B I).symm.trans
      ((Algebra.TensorProduct.congr (R := R) (.refl : B ≃ₐ[B] B) e).trans (Algebra.TensorProduct.rid R B B))
  have hc : c.toRingHom.comp (Ideal.Quotient.mk J) = (baseChangedAugmentation (T := B) p).toRingHom := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b a =>
      change c (Ideal.Quotient.mk J (b ⊗ₜ[R] a)) = baseChangedAugmentation (T := B) p (b ⊗ₜ[R] a)
      rw [baseChangedAugmentation_tmul]
      change (Algebra.TensorProduct.rid R B B)
        (Algebra.TensorProduct.congr (.refl : B ≃ₐ[B] B) e
          ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) B A B I).symm
            (Ideal.Quotient.mk J (b ⊗ₜ[R] a)))) = p a • b
      have hz : (Algebra.TensorProduct.tensorQuotientEquiv (R := R) B A B I).symm
          (Ideal.Quotient.mk J (b ⊗ₜ[R] a)) = b ⊗ₜ[R] Ideal.Quotient.mk I a :=
        Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul (R := R) B A B I b a
      rw [hz, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.rid_tmul]
      change e (Ideal.Quotient.mk I a) • b = p a • b
      have he : e (Ideal.Quotient.mk I a) = p a := Ideal.quotientKerAlgEquivOfSurjective_mk hSurj a
      rw [he]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [← hc, RingHom.ker_comp_of_injective _ c.injective, Ideal.mk_ker]

end WP.AlgebraicGeometry.MarkedCurves
