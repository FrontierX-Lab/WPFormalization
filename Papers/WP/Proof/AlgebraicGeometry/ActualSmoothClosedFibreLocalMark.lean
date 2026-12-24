import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFieldMarkRegularAtPrime
import Papers.WP.Proof.AlgebraicGeometry.RelativeOriginalSmoothMarkLocalIdeal

/-! A regular original local marking from the actual smooth branch of the closed affine fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A] [Module.Flat R A]
  (ε : A →ₐ[R] R) (m : Ideal R) [m.IsMaximal]

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R A))
private abbrev a := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
private abbrev σ := Spec.map (CommRingCat.ofHom ε.toRingHom)
private abbrev s : Spec (CommRingCat.of R) := ⟨m, inferInstance⟩
private abbrev P := relativeClosedMarkPrime ε m
private abbrev L := Localization.AtPrime (P ε m)

/-- A genuinely smooth point of the actual closed field fibre over the
original augmentation supplies a regular generator of the actual local marking ideal. -/
theorem actualSmoothClosedFibreMark_localRegularPrincipal
    (x : ↥(pullback (a m) (f (R := R) (A := A))))
    (h : letI : Field (R ⧸ m) := Ideal.Quotient.field m
      SmoothAt (pullback.fst (a m) (f (R := R) (A := A))) x)
    (hx : pullback.snd (a m) (f (R := R) (A := A)) x = σ ε (s m)) :
    ∃ g : L ε m, (RingHom.ker ε.toRingHom).map (algebraMap A (L ε m)) = Ideal.span {g} ∧
      g ∈ nonZeroDivisorsRight (L ε m) := by
  let K := R ⧸ m
  let : Field K := Ideal.Quotient.field m
  let J := m.map (algebraMap R A)
  let F := A ⧸ J
  let q := relativeClosedMarkFibreAugmentation ε m
  let t : PrimeSpectrum F := ⟨RingHom.ker q.toRingHom, RingHom.ker_isPrime q.toRingHom⟩
  let e := relativeNodeAffineClosedFibreIso (A := A) m
  let p := Spec.map (CommRingCat.ofHom (algebraMap K F))
  have he : e.hom ≫ pullback.fst (a m) f = p := relativeNodeAffineClosedFibreIso_ground (A := A) m
  have hi : e.inv ≫ p = pullback.fst (a m) f := by rw [← he, Iso.inv_hom_id_assoc]
  let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hr : e.hom ≫ pullback.snd (a m) f = r := relativeNodeAffineClosedFibreIso_source (A := A) m
  have ht : e.inv x = t := by
    apply PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    change r (e.inv x) = r t
    have hr' : e.inv ≫ r = pullback.snd (a m) f := by rw [← hr, Iso.inv_hom_id_assoc]
    rw [← Scheme.Hom.comp_apply, hr']
    refine hx.trans ?_
    apply PrimeSpectrum.ext
    exact (relativeClosedMarkFibreAugmentation_ker_comap ε m).symm
  have h' := smoothAt_transport e.symm p hi h
  change SmoothAt p (e.inv x) at h'
  rw [ht] at h'
  exact relativeOriginalSmoothMark_localRegularPrincipal ε m (actualSmoothFieldMark_regularAtPrime q h')

end WP.AlgebraicGeometry
