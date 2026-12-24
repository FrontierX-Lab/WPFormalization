import Papers.WP.Proof.AlgebraicGeometry.ActualValuationEtaleRetraction

/-! Lifting an arbitrary specified point of an étale closed fibre over a valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.HenselianValuation

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {A : Type} [CommRing A] {X : Scheme.{0}}

include K

private theorem spec_section (f : V →+* A) [Etale (Spec.map (CommRingCat.ofHom f))]
    (x : Spec (CommRingCat.of A)) (hx : Spec.map (CommRingCat.ofHom f) x = closedPoint V) :
    ∃ s : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of A),
      s ≫ Spec.map (CommRingCat.ofHom f) = 𝟙 _ ∧ s (closedPoint V) = x := by
  let : Algebra V A := f.toAlgebra
  let : Algebra.Etale V A :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (inferInstance : Etale (Spec.map (CommRingCat.ofHom f))))
  let P := (show PrimeSpectrum A from x).asIdeal
  let : P.IsPrime := (show PrimeSpectrum A from x).isPrime
  let : P.LiesOver (maximalIdeal V) :=
    ⟨congrArg (fun z : PrimeSpectrum V => z.asIdeal) hx.symm⟩
  obtain ⟨u,hu⟩ := retraction (V := V) K P
  refine ⟨Spec.map (CommRingCat.ofHom u.toRingHom), ?_, PrimeSpectrum.ext hu⟩
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext u.commutes))

private theorem affine_section [IsAffine X] (p : X ⟶ Spec (CommRingCat.of V)) [Etale p]
    (x : X) (hx : p x = closedPoint V) :
    ∃ s : Spec (CommRingCat.of V) ⟶ X, s ≫ p = 𝟙 _ ∧ s (closedPoint V) = x := by
  let m := (Spec.preimage (X.isoSpec.inv ≫ p)).hom
  have he : Spec.map (CommRingCat.ofHom m) = X.isoSpec.inv ≫ p := Spec.map_preimage _
  let : Etale (Spec.map (CommRingCat.ofHom m)) := by rw [he]; infer_instance
  have hh : Spec.map (CommRingCat.ofHom m) (X.isoSpec.hom x) = closedPoint V := by
    have hcomp : X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom m) = p := by
      rw [he, Iso.hom_inv_id_assoc]
    exact (congrArg (fun a : X ⟶ Spec (CommRingCat.of V) => a x) hcomp).trans hx
  obtain ⟨s,hs,ht⟩ := spec_section K m (X.isoSpec.hom x) hh
  refine ⟨s ≫ X.isoSpec.inv, by rw [Category.assoc, ← he, hs], ?_⟩
  rw [Scheme.Hom.comp_apply, ht]
  exact congrArg (fun a : X ⟶ X => a x) X.isoSpec.hom_inv_id

/-- Every étale neighbourhood of a specified closed-fibre point has a section
through that point, without a finite or separated hypothesis on the morphism. -/
theorem section_at (p : X ⟶ Spec (CommRingCat.of V)) [Etale p]
    (x : X) (hx : p x = closedPoint V) :
    ∃ s : Spec (CommRingCat.of V) ⟶ X, s ≫ p = 𝟙 _ ∧ s (closedPoint V) = x := by
  obtain ⟨i,z,rfl⟩ := X.affineCover.exists_eq x
  let j := X.affineCover.f i
  obtain ⟨s,hs,ht⟩ := affine_section K (j ≫ p) z hx
  exact ⟨s ≫ j, by rw [Category.assoc, hs], by rw [Scheme.Hom.comp_apply, ht]⟩

end WP.AlgebraicGeometry.MarkedCurves.HenselianValuation
