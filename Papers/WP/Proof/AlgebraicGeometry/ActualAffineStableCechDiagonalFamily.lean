import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition

/-! The geometric diagonal is the identity of the actual stable marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section SectionBase

variable {B U : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily B g n)
  (p : U ⟶ B) (j : B ⟶ U) (hj : j ≫ p = 𝟙 B)

private theorem cartesianStableBaseEquality_fst {f₀ f₁ : U ⟶ B} (h : f₀ = f₁) :
    (eqToIso (congrArg (cartesianStableFamily F) h)).hom.iso.hom ≫
        pullback.fst F.prestable.projection f₁ =
      pullback.fst F.prestable.projection f₀ := by
  subst f₁
  change 𝟙 _ ≫ pullback.fst F.prestable.projection f₀ = _
  exact Category.id_comp _

/-- Pulling back the actual marked family along a base map and its section
recovers the original marked total scheme. -/
def cartesianStableFamilySectionIso :
    cartesianStableFamily (cartesianStableFamily F p) j ≅ F :=
  (cartesianStableFamilyComposition p j).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) hj) ≪≫
    cartesianStableFamilyIdentity.app F

/-- The comparison to the original total scheme is the two actual first projections. -/
@[reassoc]
theorem cartesianStableFamilySectionIso_fst :
    (cartesianStableFamilySectionIso F p j hj).hom.iso.hom =
      pullback.fst (pullback.snd F.prestable.projection p) j ≫
        pullback.fst F.prestable.projection p := by
  let f := F.prestable.projection
  change (iteratedPullbackIso f p j).hom ≫
    (eqToIso (congrArg (cartesianStableFamily F) hj)).hom.iso.hom ≫ pullback.fst f (𝟙 B) = _
  rw [cartesianStableBaseEquality_fst F hj, iteratedPullbackIso_fst]

end SectionBase

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev d := affineOverlapDiagonal R S
private abbrev l := affineOverlapLeft R S
private abbrev r := affineOverlapRight R S

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

private abbrev sectionLeft := cartesianStableFamilySectionIso F (l (R := R) (S := S))
  (d (R := R) (S := S)) (affineOverlapDiagonal_left R S)
private abbrev sectionRight := cartesianStableFamilySectionIso F (r (R := R) (S := S))
  (d (R := R) (S := S)) (affineOverlapDiagonal_right R S)

/-- Pulling the actual pair transition back to the affine diagonal agrees
with the identity after the canonical original marked comparisons. -/
theorem actualAffineStableCechTransition_diagonal_family
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (cartesianStableFamilyFunctor (d (R := R) (S := S))).mapIso
        (actualAffineStableCechTransition F a) ≪≫ sectionRight (R := R) F =
      sectionLeft (R := R) F := by
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let u := l (R := R) (S := S)
  let v := r (R := R) (S := S)
  let w := d (R := R) (S := S)
  let q := F.prestable.projection
  let t := actualAffineStableCechTransition F a
  have ht := MarkedFamilyIso.cartesian_hom_fst t.hom w
    (cartesianStableFamily F u).prestable.section_eq
    (cartesianStableFamily F v).prestable.section_eq
  change ((cartesianStableFamilyFunctor w).map t.hom).iso.hom ≫
      pullback.fst (pullback.snd q v) w =
    pullback.fst (pullback.snd q u) w ≫ t.hom.iso.hom at ht
  change ((cartesianStableFamilyFunctor w).map t.hom).iso.hom ≫
    (sectionRight (R := R) F).hom.iso.hom = (sectionLeft (R := R) F).hom.iso.hom
  rw [cartesianStableFamilySectionIso_fst, cartesianStableFamilySectionIso_fst,
    ← Category.assoc, ht, Category.assoc]
  have hx : (pullback.fst (pullback.snd q u) w ≫ pullback.fst q u) ≫ q =
      (pullback.snd (pullback.snd q u) w ≫ w) ≫ u := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
  have hp : pullback.lift (pullback.fst (pullback.snd q u) w ≫ pullback.fst q u)
      (pullback.snd (pullback.snd q u) w ≫ w) hx = pullback.fst (pullback.snd q u) w := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd, pullback.condition]
  have htotal := actualAffineStableCechTransition_diagonal_total F a h
    (pullback.snd (pullback.snd q u) w)
    (pullback.fst (pullback.snd q u) w ≫ pullback.fst q u) hx
  change pullback.lift _ _ hx ≫ t.hom.iso.hom ≫ pullback.fst q v = _ at htotal
  rw [hp] at htotal
  exact htotal

end WP.AlgebraicGeometry.MarkedCurves
