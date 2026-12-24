import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalAmbientDiagonal
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The genuine family and its genuine point under the diagonal critical base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

/-- The actual scalar base change of the old affine hypersurface is the exact hypersurface in the changed ambient algebra. -/
def relativeNodeBaseChangedHypersurface (g : A) :
    C ⊗[R] (A ⧸ Ideal.span {g}) ≃ₐ[C] (C ⊗[R] A) ⧸ Ideal.span {(1 : C) ⊗ₜ[R] g} :=
  (Algebra.TensorProduct.tensorQuotientEquiv C A C (Ideal.span {g})).trans
    (Ideal.quotientEquivAlgOfEq C (by rw [Ideal.map_span, Set.image_singleton]; rfl))

/-- The hypersurface base change preserves the exact old function and its coefficient. -/
theorem relativeNodeBaseChangedHypersurface_tmul (g : A) (r : C) (x : A) :
    relativeNodeBaseChangedHypersurface (R := R) (C := C) g
      (r ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {g}) x) = Ideal.Quotient.mk _ (r ⊗ₜ[R] x) := by
  rw [relativeNodeBaseChangedHypersurface, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, Ideal.quotientEquivAlgOfEq_mk]

/-- The point of the actual diagonal lies over the given critical-base point and its given old ambient point. -/
theorem relativeNodeAmbientDiagonal_point (a : A →ₐ[R] C) (q : PrimeSpectrum C) :
    let p := PrimeSpectrum.comap (relativeNodeAmbientDiagonal a).toRingHom q
    p.asIdeal.comap (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := A)) = q.asIdeal ∧
      p.asIdeal.comap (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toRingHom =
        q.asIdeal.comap a.toRingHom := by
  intro p
  constructor
  · change (q.asIdeal.comap (relativeNodeAmbientDiagonal a).toRingHom).comap _ = q.asIdeal
    rw [Ideal.comap_comap]
    have h : (relativeNodeAmbientDiagonal a).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := A)) = RingHom.id C :=
      RingHom.ext fun x => (relativeNodeAmbientDiagonal a).commutes x
    rw [h, Ideal.comap_id]
  · change (q.asIdeal.comap (relativeNodeAmbientDiagonal a).toRingHom).comap _ = _
    rw [Ideal.comap_comap]
    congr 1
    ext x
    change relativeNodeAmbientDiagonal a (1 ⊗ₜ[R] x) = a x
    rw [relativeNodeAmbientDiagonal_tmul, one_mul]

end WP.AlgebraicGeometry
