import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDomainFractionModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFractionLocalization

/-! Finite maps over an actual finite extension of the generic field spread
to principal opens of the original finite domain model of that extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev affineSpecMap (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem affineSpecMap_comp (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    affineSpecMap B C ≫ affineSpecMap A B = affineSpecMap A C := by
  change Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom (algebraMap A C))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (IsScalarTower.algebraMap_apply A B C a).symm

private theorem compositeScalarFirstPullback {S T U X : Scheme.{0}}
    (s : T ⟶ S) (t : U ⟶ T) (p : X ⟶ S) :
    IsPullback (pullback.fst t (pullback.fst s p))
      (pullback.snd t (pullback.fst s p) ≫ pullback.snd s p) (t ≫ s) p :=
  (IsPullback.of_hasPullback t (pullback.fst s p)).paste_vert (IsPullback.of_hasPullback s p)

private theorem affineScalarFirstPullback (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    IsPullback (pullback.fst (affineSpecMap B C) (pullback.fst (affineSpecMap A B) p))
      (pullback.snd (affineSpecMap B C) (pullback.fst (affineSpecMap A B) p) ≫
        pullback.snd (affineSpecMap A B) p) (affineSpecMap A C) p := by
  have H := compositeScalarFirstPullback (affineSpecMap A B) (affineSpecMap B C) p
  rw [affineSpecMap_comp A B C] at H
  exact H

/-- The actual comparison of composite affine scalar pullbacks, with the
base projection retained first on each side. -/
def actualScalarFirstPullbackCompIso (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    pullback (affineSpecMap B C) (pullback.fst (affineSpecMap A B) p) ≅
      pullback (affineSpecMap A C) p :=
  (affineScalarFirstPullback A B C p).isoPullback

theorem actualScalarFirstPullbackCompIso_over
    (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    (actualScalarFirstPullbackCompIso A B C p).hom ≫ pullback.fst (affineSpecMap A C) p =
      pullback.fst (affineSpecMap B C) (pullback.fst (affineSpecMap A B) p) :=
  (affineScalarFirstPullback A B C p).isoPullback_hom_fst

private theorem actualScalarFirstPullbackCompIso_inv_over
    (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) :
    (actualScalarFirstPullbackCompIso A B C p).inv ≫
      pullback.fst (affineSpecMap B C) (pullback.fst (affineSpecMap A B) p) =
      pullback.fst (affineSpecMap A C) p := by
  rw [← actualScalarFirstPullbackCompIso_over A B C p, Iso.inv_hom_id_assoc]

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

-- The literal map over the given extension is used on both scalar restrictions.
/-- A finite map over the given finite generic extension yields a finite map
between the original models after scalar change to an actual principal open
of a finite domain model of that extension. -/
theorem exists_actualFiniteMorphism_over_fractionExtensionModel [Module.Finite K L]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) (r : Y ⟶ Spec (CommRingCat.of A))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (f : pullback (affineSpecMap A L) p ⟶ pullback (affineSpecMap A L) r)
    (hf : f ≫ pullback.fst _ _ = pullback.fst _ _) [IsFinite f] :
    ∃ B : Subalgebra A L, Module.Finite A B ∧ IsFractionRing B L ∧
      ∃ i : (FractionLocalizationIndex B)ᵒᵖ,
        let s := (actualFractionLocalizationSchemeBase B).app i
        let pB := pullback.fst (affineSpecMap A B) p
        let rB := pullback.fst (affineSpecMap A B) r
        ∃ a : pullback s pB ⟶ pullback s rB,
          IsFinite a ∧ a ≫ pullback.fst s rB = pullback.fst s pB := by
  obtain ⟨B, hB, hFrac⟩ := exists_actualFiniteDomain_fractionModel A K L
  let : IsFractionRing B L := hFrac
  let pB := pullback.fst (affineSpecMap A B) p
  let rB := pullback.fst (affineSpecMap A B) r
  let pE := actualScalarFirstPullbackCompIso A B L p
  let rE := actualScalarFirstPullbackCompIso A B L r
  let a := pE.hom ≫ f ≫ rE.inv
  have ha : a ≫ pullback.fst (affineSpecMap B L) rB = pullback.fst (affineSpecMap B L) pB := by
    simp only [a, pE, rE, rB, pB, Category.assoc, actualScalarFirstPullbackCompIso_inv_over,
      hf, actualScalarFirstPullbackCompIso_over]
  let : IsFinite a := inferInstanceAs (IsFinite (pE.hom ≫ f ≫ rE.inv))
  obtain ⟨i, fB, hFin, hOver, _⟩ := exists_actualFiniteMorphism_over_fractionLocalization B L
    pB rB a ha
  exact ⟨B, hB, hFrac, i, fB, hFin, hOver⟩

end WP.AlgebraicGeometry.MarkedCurves
