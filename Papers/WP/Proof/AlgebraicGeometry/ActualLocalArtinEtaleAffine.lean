import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtaleCompletion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! Principal étale neighborhoods cover a locally finite type complex affine scheme
if lifting across one-dimensional socle extensions holds at complex points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.LocalArtinEtale

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Étaleness is detected by the small-extension test on complex algebras. -/
theorem etale_ring [IsNoetherianRing R] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] (f : R →ₐ[ℂ] S)
    (h : RingTest f.toRingHom (algebraMap ℂ R)) : f.toRingHom.Etale := by
  let U := {s : S | ((algebraMap S (Localization.Away s)).comp f.toRingHom).Etale}
  refine RingHom.Etale.ofLocalizationSpanTarget _ U ?_ fun t => t.property
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span U) hn
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  let _ : Module.Finite ℂ (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let g : (S ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  obtain ⟨s, hs, hEt⟩ := exists_etaleAway f (g.comp (Ideal.Quotient.mkₐ ℂ m)) h
  apply hs
  change g (Ideal.Quotient.mk m s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (s := U) hEt)), map_zero]

private abbrev sp (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

private theorem sp_comp (f : R →+* S) (g : S →+* T) : sp (g.comp f) = sp g ≫ sp f := by
  rw [sp, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem sp_inj {f g : R →+* S} (e : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private theorem toRingTest (a : R →+* S) (c : ℂ →+* R)
    (h : Condition (sp a) (sp c)) : RingTest a c := by
  intro A _ _ _ s ρ he x hx hxm hk z hz
  let p := Ideal.Quotient.mk (Ideal.span {x})
  have hw : sp z ≫ sp a = sp p ≫ sp s := by rw [← sp_comp, hz, sp_comp]
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h (s.comp c) ρ he x hx hxm hk (sp s)
    (sp_comp _ _).symm (sp z) hw
  let b := (Spec.preimage t).hom
  have hb : sp b = t := Spec.map_preimage t
  refine ⟨b, ⟨sp_inj ?_, sp_inj ?_⟩, ?_⟩
  · rw [sp_comp, hb, ht]
  · rw [sp_comp, hb, ht']
  · intro u hv
    apply sp_inj
    rw [hb]
    exact hu (sp u) ⟨(sp_comp _ _).symm.trans (congrArg sp hv.1),
      (sp_comp _ _).symm.trans (congrArg sp hv.2)⟩

theorem affine {B C : CommRingCat.{0}} (p : Spec C ⟶ Spec B)
    (q : Spec B ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType p] (h : Condition p q) : Etale p := by
  let a := (Spec.preimage p).hom
  let c := (Spec.preimage q).hom
  have hp : sp a = p := Spec.map_preimage _
  have hq : sp c = q := Spec.map_preimage _
  let _ : Algebra ℂ B := c.toAlgebra
  let _ : Algebra ℂ C := (a.comp c).toAlgebra
  let _ : Algebra.FiniteType ℂ B := by
    apply RingHom.finiteType_algebraMap.mp
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (show LocallyOfFiniteType (sp c) by rw [hq]; infer_instance)
  let _ : Algebra.FiniteType ℂ C := by
    apply RingHom.finiteType_algebraMap.mp
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (show LocallyOfFiniteType (sp (a.comp c)) by rw [sp_comp, hp, hq]; infer_instance)
  let _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  let f : B →ₐ[ℂ] C := { __ := a, commutes' := fun _ => rfl }
  rw [← hp]
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact etale_ring f (toRingTest a c (by rw [hp, hq]; exact h))

end WP.AlgebraicGeometry.LocalArtinEtale
