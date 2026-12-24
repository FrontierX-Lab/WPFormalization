import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalBaseFamily
import Mathlib.RingTheory.RingHom.Etale

/-! The actual étale base-change map of the original relative affine hypersurface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

variable {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
variable [Algebra R A] [Algebra R C]

/-- The canonical ring map of the original affine equation to its actual scalar-base-changed equation. -/
def relativeNodeEtaleHypersurfaceBaseHom (g : A) :
    (A ⧸ Ideal.span {g}) →ₐ[R]
      ((C ⊗[R] A) ⧸ Ideal.span {(1 : C) ⊗ₜ[R] g}) :=
  ((relativeNodeBaseChangedHypersurface (R := R) (C := C) g).toAlgHom.restrictScalars R).comp
    Algebra.TensorProduct.includeRight

/-- Actual scalar base change keeps the original function as the exact right tensor factor. -/
theorem relativeNodeEtaleHypersurfaceBaseHom_mk (g x : A) :
    relativeNodeEtaleHypersurfaceBaseHom (R := R) (C := C) g (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((1 : C) ⊗ₜ[R] x) :=
  relativeNodeBaseChangedHypersurface_tmul g 1 x

/-- The actual hypersurface base-change map is étale when the actual change of coefficients is étale. -/
theorem relativeNodeEtaleHypersurfaceBaseHom_etale [Etale R C] (g : A) :
    (relativeNodeEtaleHypersurfaceBaseHom (R := R) (C := C) g).toRingHom.Etale := by
  let Q := A ⧸ Ideal.span {g}
  let E := C ⊗[R] Q
  let D := Q ⊗[R] C
  let U := (C ⊗[R] A) ⧸ Ideal.span {(1 : C) ⊗ₜ[R] g}
  let e₀ : E ≃ₐ[R] D := Algebra.TensorProduct.comm R C Q
  let e₁ : E ≃ₐ[R] U := (relativeNodeBaseChangedHypersurface (R := R) (C := C) g).restrictScalars R
  let inc : Q →+* E := Algebra.TensorProduct.includeRight.toRingHom
  have hInc : inc = e₀.symm.toRingHom.comp (algebraMap Q D) := by
    apply RingHom.ext
    intro x
    change (1 : C) ⊗ₜ[R] x = e₀.symm (x ⊗ₜ[R] (1 : C))
    rfl
  have h1 : e₀.symm.toRingHom.Etale := RingHom.Etale.of_bijective e₀.symm.bijective
  have h2 : e₁.toRingHom.Etale := RingHom.Etale.of_bijective e₁.bijective
  have h0 : (algebraMap Q D).Etale := RingHom.etale_algebraMap.mpr inferInstance
  change (e₁.toRingHom.comp inc).Etale
  rw [hInc]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ h0 h1) h2

end WP.AlgebraicGeometry
