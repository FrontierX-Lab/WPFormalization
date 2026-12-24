import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationAffine
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.DedekindDomain.PID

/-! The actual absolute normalization is the identity on an integrally
closed affine domain and on any actual affine étale chart above it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem iso_of_affine_appTop {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsIso f.appTop] : IsIso f := by
  have h : f ≫ Y.toSpecΓ = X.toSpecΓ ≫ Spec.map f.appTop := Scheme.toSpecΓ_naturality f
  exact IsIso.of_isIso_fac_right h

variable (A : Type) [CommRing A] [IsIntegrallyClosed A]

set_option maxHeartbeats 1800000 in
-- Compare global sections with the literal original inclusion in the true total quotient ring.
/-- The actual affine normalization in the true total quotient is an
isomorphism when the original source ring is integrally closed. -/
theorem actualNormalAffine_absoluteNormalization_isIso :
    IsIso (actualAffineTotalQuotientMap A).fromNormalization := by
  let Q := FractionRing A
  let X := Spec (CommRingCat.of A)
  let Y := Spec (CommRingCat.of Q)
  let f := actualAffineTotalQuotientMap A
  let a := Γ(X, ⊤)
  let b := Γ(Y, f ⁻¹ᵁ (⊤ : X.Opens))
  let c : a ≅ CommRingCat.of A := Scheme.ΓSpecIso _
  let d : b ≅ CommRingCat.of Q := Scheme.ΓSpecIso _
  have hCd : f.app ⊤ ≫ d.hom = c.hom ≫ CommRingCat.ofHom (algebraMap A Q) :=
    Scheme.ΓSpecIso_naturality _
  let _ : Algebra a b := (f.app ⊤).hom.toAlgebra
  let _ : Algebra a Q := ((algebraMap A Q).comp c.hom.hom).toAlgebra
  let _ : IsIntegrallyClosed a := IsIntegrallyClosed.of_equiv c.commRingCatIsoToRingEquiv.symm
  let _ : IsFractionRing a Q :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
      (S := Q) c.commRingCatIsoToRingEquiv.symm).mp inferInstance
  let e : b ≃ₐ[a] Q := {
    toRingEquiv := d.commRingCatIsoToRingEquiv
    commutes' := fun r ↦ ConcreteCategory.congr_hom hCd r }
  let _ : IsFractionRing a b := IsFractionRing.of_algEquiv e.symm
  let u := CommRingCat.ofHom (algebraMap a (integralClosure a b))
  let _ : IsIso u := (ConcreteCategory.isIso_iff_bijective _).mpr <| by
    constructor
    · intro x y h
      exact IsFractionRing.injective a b (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff b).mp ‹IsIntegrallyClosed a› x.property
      exact ⟨y, Subtype.ext hy⟩
  let _ : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  let _ : IsIso f.fromNormalization.appTop := by
    change IsIso (f.fromNormalization.app ⊤)
    rw [f.fromNormalization_app (isAffineOpen_top X)]
    exact inferInstanceAs (IsIso (u ≫ _))
  exact iso_of_affine_appTop f.fromNormalization

/-- Every actual affine étale chart of an integrally closed affine
domain has an isomorphic original absolute normalization. -/
theorem actualEtaleNormalAffine_absoluteNormalization_isIso [IsNoetherianRing A] [IsReduced A]
    (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T] :
    IsIso (actualAffineTotalQuotientMap T).fromNormalization := by
  let f := actualAffineTotalQuotientMap A
  let s := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let _ : IsIso f.fromNormalization := actualNormalAffine_absoluteNormalization_isIso A
  let e := actualReducedAffineEtale_absNormalizationPullbackIso A T
  have h := actualReducedAffineEtale_absNormalizationPullbackIso_over A T
  let _ : IsIso (pullback.snd f.fromNormalization s) := inferInstance
  rw [← h]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
