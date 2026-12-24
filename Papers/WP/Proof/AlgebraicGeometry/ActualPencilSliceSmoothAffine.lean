import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtale

/-! Smoothness from existence on the one-dimensional socle extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S]

theorem smooth_of_etale {f : R →+* S} (h : f.Etale) : f.Smooth := by
  have : Etale (sp f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (inferInstance : Smooth (sp f))

/-- At each complex point, choose a basis of the relative tangent dual and
realize it by regular functions. These give étale coordinates on a principal
neighborhood of the point. -/
theorem smooth_away [IsNoetherianRing R] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] (f : R →ₐ[ℂ] S) (p : S →ₐ[ℂ] ℂ)
    (h : Lifts f.toRingHom (algebraMap ℂ R)) :
    ∃ s : S, p s ≠ 0 ∧ ((algebraMap S (Localization.Away s)).comp f.toRingHom).Smooth := by
  let : Module.Finite ℂ (tangent f.toRingHom p.toRingHom) :=
    tangent_finite _ _ (algebraMap ℂ R) (RingHom.ext f.commutes)
  obtain ⟨ι, _, y, hy⟩ := select f.toRingHom p.toRingHom (id : S → S)
    (fun D hD => Subtype.ext (funext hD))
  obtain ⟨s, hs, he⟩ := etale_chart y f p h hy
  have hc : (C : R →+* MvPolynomial ι R).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have hv := hc.comp (smooth_of_etale he)
  rw [RingHom.comp_assoc, eval₂Hom_comp_C] at hv
  exact ⟨s, hs, hv⟩

theorem smooth_ring [IsNoetherianRing R] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] (f : R →ₐ[ℂ] S)
    (h : Lifts f.toRingHom (algebraMap ℂ R)) : f.toRingHom.Smooth := by
  let U := {s : S | ((algebraMap S (Localization.Away s)).comp f.toRingHom).Smooth}
  refine RingHom.Smooth.ofLocalizationSpanTarget _ U ?_ fun t => t.property
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span U) hn
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  let _ : Module.Finite ℂ (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let g : (S ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  obtain ⟨s, hs, hEt⟩ := smooth_away f (g.comp (Ideal.Quotient.mkₐ ℂ m)) h
  apply hs
  change g (Ideal.Quotient.mk m s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (s := U) hEt)), map_zero]

theorem smooth_affine {B C : CommRingCat.{0}} (p : Spec C ⟶ Spec B)
    (q : Spec B ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType p] (h : Condition p q) : Smooth p := by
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
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact smooth_ring f (Condition.lifts (a := a) (c := c) (by rw [hp, hq]; exact h))


end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
