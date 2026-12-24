import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelationSchemes
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoLimitProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerRepresentableDiagonal

/-! The actual affine marked diagonal is locally of finite presentation on arbitrary
bases. The finite relation diagram avoids Noetherian assumptions on the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.FiniteRelations

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F G : StableMarkedCurveFamily S g n) (Y : Over S)
    (E : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y)

include E in
private theorem finitePresentation_of_chart {R A B : Type} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.FinitePresentation R A]
    (f : A →ₐ[R] B) (hf : Function.Surjective f)
    (s : Spec (CommRingCat.of R) ⟶ S) (x : Spec (CommRingCat.of B) ⟶ Y.left)
    (h : IsPullback x (Spec.algebraMap R B) Y.hom s) : Algebra.FinitePresentation R B := by
  classical
  let c := schemeCone f
  let D := schemes f
  let t : D ⟶ (Functor.const _).obj S := schemeBase f ≫ (Functor.const _).map s
  let q := Spec.algebraMap R B ≫ s
  have hw (i : (Index f)ᵒᵖ) : c.π.app i ≫ t.app i = q :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ s) (schemeCone_base f i))
  let : ∀ i, IsAffine (D.obj i) := schemeAffine f
  let : ∀ {i j} (u : i ⟶ j), IsAffineHom (D.map u) := fun u => schemeAffineMap f u
  obtain ⟨i, y, hy, he⟩ := actualMarkedIsoRepresentative_factors_through_stage D t c q hw
    (schemeLimit f hf) F G Y E x h.w
  let z := h.lift y ((schemeBase f).app i) hy
  have h₁ : z ≫ x = y := h.lift_fst _ _ _
  have h₂ : z ≫ Spec.algebraMap R B = (schemeBase f).app i := h.lift_snd _ _ _
  apply finitePresentation_of_scheme_stage f i z h₂
  apply h.hom_ext
  · rw [Category.assoc, h₁, Category.id_comp]
    exact he
  · rw [Category.assoc, h₂, Category.id_comp]
    exact schemeCone_base f i

include E in
private theorem presentation_on_affine {R : CommRingCat.{0}} (s : Spec R ⟶ S)
    [IsAffineHom Y.hom] [LocallyOfFiniteType Y.hom] :
    LocallyOfFinitePresentation (pullback.snd Y.hom s) := by
  let X := pullback Y.hom s
  let p := pullback.snd Y.hom s
  let : IsAffine X := isAffine_of_isAffineHom p
  let B := Γ(X, ⊤)
  let f := Spec.preimage (X.isoSpec.inv ≫ p)
  let : Algebra R B := f.hom.toAlgebra
  have he : Spec.algebraMap R B = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map f) := by
    rw [show Spec.map f = X.isoSpec.inv ≫ p from he]
    infer_instance
  let ht' : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht)
  let x := X.isoSpec.inv ≫ pullback.fst Y.hom s
  have hc : IsPullback x (Spec.algebraMap R B) Y.hom s := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ X.isoSpec.symm rfl he.symm
    rw [he]
    exact (Category.assoc _ _ _).trans ((congrArg (fun z => X.isoSpec.inv ≫ z)
      pullback.condition).trans (Category.assoc _ _ _).symm)
  obtain ⟨I, m, hm⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    ht'
  have hfp := finitePresentation_of_chart F G Y E m hm s x hc
  apply (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
    X.isoSpec.inv p).mp
  rw [← he]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr hfp)

include E in
/-- Every affine finite type representative of the isomorphism sheaf of the original
stable marked families is locally of finite presentation, over any scheme. -/
theorem actualMarkedIsoRepresentative_locallyOfFinitePresentation
    [IsAffineHom Y.hom] [LocallyOfFiniteType Y.hom] : LocallyOfFinitePresentation Y.hom := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @LocallyOfFinitePresentation)
    S.affineCover).mpr
  exact fun i => presentation_on_affine F G Y E (S.affineCover.f i)

/-- Local finite presentation of the actual diagonal throughout the stable range
of the original complex stack, including arbitrary non-Noetherian scheme tests. -/
theorem exists_actualStableMarkedRepresentative_finitePresentation
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (hRange : 2 < 2 * g + n) :
    ∃ Z : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Z) ∧
      IsAffineHom Z.hom ∧ LocallyOfFinitePresentation Z.hom ∧ FormallyUnramified Z.hom ∧
      LocallyQuasiFinite Z.hom := by
  obtain ⟨Z, ⟨e⟩, ha, ht, hu, hq⟩ :=
    exists_actualStableMarkedRepresentative_overComplexScheme F G p hRange
  exact ⟨Z, ⟨e⟩, ha, actualMarkedIsoRepresentative_locallyOfFinitePresentation F G Z e, hu, hq⟩

end WP.AlgebraicGeometry.MarkedCurves
