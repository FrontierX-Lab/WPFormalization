import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! Associativity of Cartesian comparisons on the actual marked stable families. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U V X : Scheme.{0}}

private theorem pullbackBaseCongr_fst (p : X ⟶ S) {f g : V ⟶ S} (h : f = g) :
    eqToHom (congrArg (fun k : V ⟶ S => pullback p k) h) ≫ pullback.fst p g = pullback.fst p f := by
  subst g
  simp

private theorem pullbackBaseCongr_snd (p : X ⟶ S) {f g : V ⟶ S} (h : f = g) :
    eqToHom (congrArg (fun k : V ⟶ S => pullback p k) h) ≫ pullback.snd p g = pullback.snd p f := by
  subst g
  simp

private def compareFirstTwoPullbacks (p : X ⟶ S) (f : T ⟶ S) (u : U ⟶ T) (w : V ⟶ U) :
    pullback (pullback.snd (pullback.snd p f) u) w ⟶ pullback (pullback.snd p (u ≫ f)) w :=
  pullback.lift
    (pullback.fst _ w ≫ (iteratedPullbackIso p f u).hom)
    (pullback.snd _ w)
    (by rw [Category.assoc, iteratedPullbackIso_snd, pullback.condition])

/-- The two Cartesian identifications of a triple base change agree on the
total scheme. They preserve both projections into the original scheme and
the final base. -/
private theorem iterated_stable_cartesian_associativity (p : X ⟶ S)
    (f : T ⟶ S) (u : U ⟶ T) (w : V ⟶ U) :
    (iteratedPullbackIso (pullback.snd p f) u w).hom ≫
      (iteratedPullbackIso p f (w ≫ u)).hom =
    compareFirstTwoPullbacks p f u w ≫
      (iteratedPullbackIso p (u ≫ f) w).hom ≫
        eqToHom (congrArg (fun k : V ⟶ S => pullback p k) (Category.assoc w u f).symm) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, iteratedPullbackIso_fst, iteratedPullbackIso_fst_assoc,
      pullbackBaseCongr_fst, compareFirstTwoPullbacks, pullback.lift_fst_assoc]
  · simp only [Category.assoc, iteratedPullbackIso_snd,
      pullbackBaseCongr_snd, compareFirstTwoPullbacks, pullback.lift_snd]

/-- A base change followed by the identity has the same Cartesian comparison
as the first projection from the final pullback. -/
private theorem stable_cartesian_identity_at_target (p : X ⟶ S) (f : T ⟶ S) :
    (iteratedPullbackIso p f (𝟙 T)).hom ≫
      eqToHom (congrArg (fun k : T ⟶ S => pullback p k) (Category.id_comp f)) =
    pullback.fst (pullback.snd p f) (𝟙 T) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackBaseCongr_fst p (Category.id_comp f), iteratedPullbackIso_fst]
  · rw [Category.assoc, pullbackBaseCongr_snd p (Category.id_comp f), iteratedPullbackIso_snd,
      pullback.condition, Category.comp_id]

/-- An identity followed by base change agrees with the comparison induced
by the first projection of the identity pullback. -/
private theorem stable_cartesian_identity_at_source (p : X ⟶ S) (f : T ⟶ S) :
    (iteratedPullbackIso p (𝟙 S) f).hom ≫
      eqToHom (congrArg (fun k : T ⟶ S => pullback p k) (Category.comp_id f)) =
    pullback.lift
      (pullback.fst (pullback.snd p (𝟙 S)) f ≫ pullback.fst p (𝟙 S))
      (pullback.snd (pullback.snd p (𝟙 S)) f)
      (by rw [Category.assoc, pullback.condition, Category.comp_id, pullback.condition]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackBaseCongr_fst p (Category.comp_id f),
      iteratedPullbackIso_fst, pullback.lift_fst]
  · rw [Category.assoc, pullbackBaseCongr_snd p (Category.comp_id f),
      iteratedPullbackIso_snd, pullback.lift_snd]

private theorem stable_family_eqToHom_total {B : Scheme.{0}} {g n : ℕ} {F G : StableMarkedCurveFamily B g n}
    (h : F = G) :
    (eqToHom h).iso.hom = eqToHom (congrArg (fun F : StableMarkedCurveFamily B g n =>
      F.prestable.curve) h) := by
  subst G
  rfl

/-- The associativity diagram for pullback on the actual groupoid of stable
marked families commutes as an equality of marked isomorphisms. -/
theorem cartesianStableFamily_composition_associative {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) (u : U ⟶ T) (w : V ⟶ U) :
    (cartesianStableFamilyComposition u w).hom.app (cartesianStableFamily F f) ≫
      (cartesianStableFamilyComposition f (w ≫ u)).hom.app F =
    (cartesianStableFamilyFunctor w).map ((cartesianStableFamilyComposition f u).hom.app F) ≫
      (cartesianStableFamilyComposition (u ≫ f) w).hom.app F ≫
      eqToHom (congrArg (cartesianStableFamily F) (Category.assoc w u f).symm) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let p := F.prestable.projection
  let a := (cartesianStableFamilyComposition f u).hom.app F
  have hEq := stable_family_eqToHom_total
    (congrArg (cartesianStableFamily F) (Category.assoc w u f).symm)
  change _ = eqToHom (congrArg (fun k : V ⟶ S => pullback p k)
    (Category.assoc w u f).symm) at hEq
  have hMap : ((cartesianStableFamilyFunctor w).map a).iso.hom =
      compareFirstTwoPullbacks p f u w := by
    apply pullback.hom_ext
    · exact (MarkedFamilyIso.cartesian_hom_fst a w _ _).trans
        (pullback.lift_fst _ _ _).symm
    · exact (MarkedFamilyIso.hom_over _).trans (pullback.lift_snd _ _ _).symm
  change (iteratedPullbackIso (pullback.snd p f) u w).hom ≫
      (iteratedPullbackIso p f (w ≫ u)).hom =
    ((cartesianStableFamilyFunctor w).map a).iso.hom ≫
      (iteratedPullbackIso p (u ≫ f) w).hom ≫
      (eqToHom (congrArg (cartesianStableFamily F) (Category.assoc w u f).symm)).iso.hom
  rw [hMap, hEq]
  exact iterated_stable_cartesian_associativity p f u w

/-- The identity comparison at the new base is the actual first projection
from the final identity pullback. -/
theorem cartesianStableFamily_composition_identity_target {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) :
    (cartesianStableFamilyComposition f (𝟙 T)).hom.app F ≫
        eqToHom (congrArg (cartesianStableFamily F) (Category.id_comp f)) =
      (cartesianStableFamilyIdentity (S := T)).hom.app (cartesianStableFamily F f) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let p := F.prestable.projection
  have hEq := stable_family_eqToHom_total
    (congrArg (cartesianStableFamily F) (Category.id_comp f))
  change _ = eqToHom (congrArg (fun k : T ⟶ S => pullback p k) (Category.id_comp f)) at hEq
  change (iteratedPullbackIso p f (𝟙 T)).hom ≫
      (eqToHom (congrArg (cartesianStableFamily F) (Category.id_comp f))).iso.hom =
        pullback.fst (pullback.snd p f) (𝟙 T)
  rw [hEq]
  exact stable_cartesian_identity_at_target p f

/-- Pulling back the original identity comparison commutes with the
composition comparison on the actual family. -/
theorem cartesianStableFamily_composition_identity_source {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) :
    (cartesianStableFamilyComposition (𝟙 S) f).hom.app F ≫
        eqToHom (congrArg (cartesianStableFamily F) (Category.comp_id f)) =
      (cartesianStableFamilyFunctor f).map ((cartesianStableFamilyIdentity (S := S)).hom.app F) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let p := F.prestable.projection
  have hEq := stable_family_eqToHom_total
    (congrArg (cartesianStableFamily F) (Category.comp_id f))
  change _ = eqToHom (congrArg (fun k : T ⟶ S => pullback p k) (Category.comp_id f)) at hEq
  let identity := (cartesianStableFamilyIdentity (S := S)).hom.app F
  change (iteratedPullbackIso p (𝟙 S) f).hom ≫
      (eqToHom (congrArg (cartesianStableFamily F) (Category.comp_id f))).iso.hom =
        ((cartesianStableFamilyFunctor f).map identity).iso.hom
  rw [hEq]
  refine (stable_cartesian_identity_at_source p f).trans ?_
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact (MarkedFamilyIso.cartesian_hom_fst identity f _ _).symm
  · rw [pullback.lift_snd]
    exact (MarkedFamilyIso.hom_over _).symm

end WP.AlgebraicGeometry.MarkedCurves
