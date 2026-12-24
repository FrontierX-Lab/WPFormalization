import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedLocalPoleRing
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineChartIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeFixedStalkNaturality
import Mathlib.AlgebraicGeometry.Stalk

/-! An original marked isomorphism transports the actual augmentation of the closed marked stalk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] [IsLocalRing R] (A B : R)

private abbrev X := projectiveCurve R A B
private abbrev M := ShortCubicMarkedLocalRing R A B
private abbrev j := algebraMap (chartRing R A B 1) (M R A B)
private abbrev ε := shortCubic_markedLocalEvaluation R A B
private abbrev p := shortCubic_markedClosedPrime R A B
private abbrev x := intoCurve R A B 1 (p R A B)

/-- The actual local scheme enters through the original Y chart. -/
def shortCubic_fromMarkedLocal : Spec (CommRingCat.of (M R A B)) ⟶ X R A B :=
  Spec.map (CommRingCat.ofHom (j R A B)) ≫ intoCurve R A B 1

private theorem mark_closedPoint_eq :
    mark R A B (IsLocalRing.closedPoint R) = x R A B := rfl

private def markedLocalStalkIso :
    (X R A B).presheaf.stalk (x R A B) ≅ CommRingCat.of (M R A B) :=
  letI : IsOpenImmersion (intoCurve R A B 1) := by unfold intoCurve; infer_instance
  asIso ((intoCurve R A B 1).stalkMap (p R A B)) ≪≫
    Spec.stalkIso (CommRingCat.of (chartRing R A B 1)) (p R A B)

private theorem shortCubic_fromMarkedLocal_stalk :
    Spec.map (markedLocalStalkIso R A B).hom ≫ (X R A B).fromSpecStalk (x R A B) =
      shortCubic_fromMarkedLocal R A B := by
  rw [markedLocalStalkIso, Iso.trans_hom, Spec.map_comp_assoc, asIso_hom,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq, ← Spec.map_comp_assoc,
    ← Spec.algebraMap_stalkIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem fromMarkedLocal_mark :
    Spec.map (CommRingCat.ofHom (ε R A B)) ≫ shortCubic_fromMarkedLocal R A B = mark R A B := by
  rw [shortCubic_fromMarkedLocal, ← Spec.map_comp_assoc, mark]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact shortCubic_markedLocalEvaluation_ground R A B

private theorem fromMarkedLocal_mono : Mono (shortCubic_fromMarkedLocal R A B) := by
  rw [← shortCubic_fromMarkedLocal_stalk]
  infer_instance

variable {R A B} {A' B' : R} (e : MarkedCubicIso R A B A' B')

private theorem markedLocalPoint_pullback :
    e.iso.hom (x R A B) = x R A' B' := by
  rw [← mark_closedPoint_eq, ← mark_closedPoint_eq]
  change (mark R A B ≫ e.iso.hom) (IsLocalRing.closedPoint R) = _
  rw [e.marks 0]

/-- The actual isomorphism on the original marked local rings. -/
def markedCubicIso_localPoleRing : M R A' B' ≃+* M R A B :=
  ((markedLocalStalkIso R A' B').symm ≪≫
    stalkIsoAtImage e.iso (x R A B) (x R A' B') (markedLocalPoint_pullback e) ≪≫
    markedLocalStalkIso R A B).commRingCatIsoToRingEquiv

private theorem stalkIso_fromSpec {X Y : Scheme.{0}} (E : X ≅ Y) (x : X) (y : Y) (h : E.hom x = y) :
    Spec.map (stalkIsoAtImage E x y h).hom ≫ Y.fromSpecStalk y = X.fromSpecStalk x ≫ E.hom := by
  subst y
  rw [stalkIsoAtImage, Iso.trans_hom, Spec.map_comp_assoc]
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, asIso_hom,
    Spec.map_id]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk E.hom

theorem markedCubicIso_localPoleRing_intoCurve :
    Spec.map (CommRingCat.ofHom (markedCubicIso_localPoleRing e).toRingHom) ≫
      shortCubic_fromMarkedLocal R A' B' = shortCubic_fromMarkedLocal R A B ≫ e.iso.hom := by
  rw [← shortCubic_fromMarkedLocal_stalk, ← shortCubic_fromMarkedLocal_stalk]
  change Spec.map ((markedLocalStalkIso R A' B').inv ≫
    (stalkIsoAtImage e.iso (x R A B) (x R A' B') (markedLocalPoint_pullback e)).hom ≫
      (markedLocalStalkIso R A B).hom) ≫
      Spec.map (markedLocalStalkIso R A' B').hom ≫ (X R A' B').fromSpecStalk (x R A' B') = _
  simp only [Spec.map_comp, Category.assoc]
  have hCancel : Spec.map (markedLocalStalkIso R A' B').inv ≫
      Spec.map (markedLocalStalkIso R A' B').hom ≫ (X R A' B').fromSpecStalk (x R A' B') =
      (X R A' B').fromSpecStalk (x R A' B') := by
    rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  rw [hCancel, stalkIso_fromSpec]

theorem markedCubicIso_localPoleRing_evaluation (r : M R A' B') :
    ε R A B (markedCubicIso_localPoleRing e r) = ε R A' B' r := by
  let : Mono (shortCubic_fromMarkedLocal R A' B') := fromMarkedLocal_mono R A' B'
  let k := CommRingCat.ofHom (markedCubicIso_localPoleRing e).toRingHom
  have h : Spec.map (k ≫ CommRingCat.ofHom (ε R A B)) =
      Spec.map (CommRingCat.ofHom (ε R A' B')) := by
    apply (cancel_mono (shortCubic_fromMarkedLocal R A' B')).mp
    rw [Spec.map_comp_assoc, markedCubicIso_localPoleRing_intoCurve, ← Category.assoc,
      fromMarkedLocal_mark, fromMarkedLocal_mark, e.marks 0]
  exact congrArg (fun m => m r) (Spec.map_injective h)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
