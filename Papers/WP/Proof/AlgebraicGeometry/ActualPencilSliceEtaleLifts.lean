import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceCondition

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice


variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    (f : R →+* S) (I : Ideal A) (hI : I ^ 2 = ⊥) (s : R →+* A) (z : S →+* A ⧸ I)
    (hz : z.comp f = (Ideal.Quotient.mk I).comp s)

include hI hz in
theorem etale_lift (he : f.Etale) :
    ∃! t : S →+* A, t.comp f = s ∧ (Ideal.Quotient.mk I).comp t = z := by
  let : Algebra R A := s.toAlgebra
  let : Algebra R S := f.toAlgebra
  let : Algebra.Etale R S := RingHom.etale_algebraMap.mp he
  let z' : S →ₐ[R] A ⧸ I := ⟨z, fun x => DFunLike.congr_fun hz x⟩
  have h := Algebra.FormallyEtale.iff_comp_bijective.mp
    (inferInstance : Algebra.FormallyEtale R S) I hI
  obtain ⟨u, hu⟩ := h.2 z'
  refine ⟨u.toRingHom, ⟨RingHom.ext u.commutes, RingHom.ext fun x => DFunLike.congr_fun hu x⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  let v : S →ₐ[R] A := ⟨t, fun x => DFunLike.congr_fun ht x⟩
  have hv : v = u := h.1 ((AlgHom.ext fun x => DFunLike.congr_fun ht' x).trans hu.symm)
  exact congrArg AlgHom.toRingHom hv

include hI hz in
theorem etale_away_lift (r : S) (he : ((algebraMap S (Localization.Away r)).comp f).Etale)
    (hr : IsUnit (z r)) :
    ∃! t : S →+* A, t.comp f = s ∧ (Ideal.Quotient.mk I).comp t = z := by
  let l := algebraMap S (Localization.Away r)
  let q := Ideal.Quotient.mk I
  let w : Localization.Away r →+* A ⧸ I := IsLocalization.Away.lift r hr
  have hw : w.comp l = z := by
    exact RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := Localization.Away r) r hr x)
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := etale_lift (l.comp f) I hI s w
    (by rw [← RingHom.comp_assoc, hw, hz]) he
  refine ⟨t.comp l, ⟨by rw [RingHom.comp_assoc, ht],
    by rw [← RingHom.comp_assoc, ht', hw]⟩, ?_⟩
  rintro b ⟨hb, hb'⟩
  have hbr : IsUnit (b r) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2, hI⟩)).mp
    exact (show q (b r) = z r from DFunLike.congr_fun hb' r).symm ▸ hr
  let k : Localization.Away r →+* A := IsLocalization.Away.lift r hbr
  have hk : k.comp l = b := by
    exact RingHom.ext (fun x => IsLocalization.Away.lift_eq (S := Localization.Away r) r hbr x)
  have ht₁ : k = t := by
    refine hu k ⟨by rw [← RingHom.comp_assoc, hk, hb], ?_⟩
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    change (q.comp k).comp l = w.comp l
    rw [RingHom.comp_assoc, hk, hb', hw]
  rw [← ht₁, hk]

open MvPolynomial

include hI in
theorem etale_away_coordinates {ι : Type} (y : ι → S) (r : S)
    (he : ((algebraMap S (Localization.Away r)).comp (eval₂Hom f y)).Etale)
    (hr : IsUnit (z r)) (hz : z.comp f = (Ideal.Quotient.mk I).comp s)
    (v : ι → A) (hv : ∀ i, z (y i) = Ideal.Quotient.mk I (v i)) :
    ∃! t : S →+* A, t.comp f = s ∧ (Ideal.Quotient.mk I).comp t = z ∧
      ∀ i, t (y i) = v i := by
  have h : z.comp (eval₂Hom f y) = (Ideal.Quotient.mk I).comp (eval₂Hom s v) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply, eval₂Hom_C]
      exact DFunLike.congr_fun hz x
    intro i
    rw [RingHom.comp_apply, eval₂Hom_X', RingHom.comp_apply, eval₂Hom_X', hv]
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := etale_away_lift _ I hI _ z h r he hr
  have hc (x : R) := DFunLike.congr_fun ht (C x)
  have hx (i : ι) := DFunLike.congr_fun ht (X i)
  simp only [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_X'] at hc hx
  refine ⟨t, ⟨RingHom.ext hc, ht', hx⟩, ?_⟩
  rintro k ⟨hk, hk', hkv⟩
  refine hu k ⟨?_, hk'⟩
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
    exact DFunLike.congr_fun hk x
  intro i
  rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X', hkv]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
