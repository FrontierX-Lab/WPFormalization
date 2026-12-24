import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFieldMarkStandardAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothLineMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.FieldMarkRegularAtPrime

/-! Regular principality of the chosen rational mark on the actual smooth field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A] (ε : A →ₐ[K] K)

private theorem actualStandardSmoothFieldMark_regularAtPrime
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K A] : fieldMarkRegularAtPrime ε := by
  obtain ⟨b, hb, s, hs, g, hG, hRegular⟩ := actualStandardSmoothLineMarkedIdeal_regularPrincipal ε
  let V := Localization.Away b
  have hUnit (a : Submonoid.powers b) : IsUnit (ε a) := by
    rcases a with ⟨a, n, rfl⟩
    change IsUnit (ε (b ^ n))
    rw [map_pow, hb, one_pow]
    exact isUnit_one
  obtain ⟨r, hr, hKer⟩ := relativeNodeSectionLocalization_exists (F := V) ε (Submonoid.powers b) hUnit
  have he : r = s := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    exact RingHom.ext fun x => (hr x).trans (hs x).symm
  have hPrincipal : RingHom.ker r.toRingHom = Ideal.span {g} :=
    (congrArg (fun f : V →ₐ[K] K => RingHom.ker f.toRingHom) he).trans hG
  have hR : fieldMarkRegularAtPrime r := fieldMarkRegularAtPrime_of_regularPrincipal (A := V) r g hPrincipal hRegular
  exact fieldMarkRegularAtPrime_of_principalChart (A := A) ε b r (AlgHom.ext hr) hKer hR

/-- Smoothness of the actual field fibre near the specified rational point
makes its original augmentation ideal regular principal in its local ring. -/
theorem actualSmoothFieldMark_regularAtPrime
    (h : WP.Geometry.Prestable.SmoothAt (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (⟨RingHom.ker ε.toRingHom, RingHom.ker_isPrime ε.toRingHom⟩ : PrimeSpectrum A)) :
    fieldMarkRegularAtPrime ε := by
  obtain ⟨d, _, q, c, hc, hq, hKer, hStd⟩ := actualSmoothFieldMark_standardAffineChart ε h
  let D := Localization.Away d
  let T := Localization.Away c
  let : IsNoetherianRing D := IsLocalization.isNoetherianRing (Submonoid.powers d) D inferInstance
  let : IsNoetherianRing T := IsLocalization.isNoetherianRing (Submonoid.powers c) T inferInstance
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 K T := hStd
  have hUnit (a : Submonoid.powers c) : IsUnit (q a) := by
    rcases a with ⟨a, n, rfl⟩
    change IsUnit (q (c ^ n))
    rw [map_pow]
    exact IsUnit.pow n (isUnit_iff_ne_zero.mpr hc)
  obtain ⟨r, hr, hKerR⟩ := relativeNodeSectionLocalization_exists (F := T) q (Submonoid.powers c) hUnit
  have hRegT : fieldMarkRegularAtPrime r := actualStandardSmoothFieldMark_regularAtPrime (A := T) r
  have hRegD : fieldMarkRegularAtPrime q := fieldMarkRegularAtPrime_of_principalChart q c r
    (AlgHom.ext hr) hKerR hRegT
  exact fieldMarkRegularAtPrime_of_principalChart ε d q hq hKer hRegD

end WP.AlgebraicGeometry
