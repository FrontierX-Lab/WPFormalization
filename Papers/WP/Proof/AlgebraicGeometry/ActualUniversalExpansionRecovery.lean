import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldRelation
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionComparison

/-! Recover the original curve with its section, including sections through nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


private theorem detect_lift {K : Type} [Field K] [IsAlgClosed K] {S X Y : Scheme.{0}}
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q] (u : X ⟶ Y) (hu : u ≫ q = p)
    (y : Spec (CommRingCat.of K) ⟶ S) (a b : Spec (CommRingCat.of K) ⟶ X)
    (ha : a ≫ p = y) (hb : b ≫ p = y) :
    let a' := pullback.lift a (𝟙 _) (ha.trans (Category.id_comp y).symm)
    let b' := pullback.lift b (𝟙 _) (hb.trans (Category.id_comp y).symm)
    let v : pullback p y ⟶ pullback q y :=
      pullback.lift (pullback.fst p y ≫ u) (pullback.snd p y) (by
        rw [Category.assoc, hu]
        exact pullback.condition)
    a ≫ u = b ≫ u ↔ v (a' (IsLocalRing.closedPoint K)) = v (b' (IsLocalRing.closedPoint K)) := by
  intro a' b' v
  have h₁ : (a' ≫ v) ≫ pullback.fst q y = a ≫ u := by
    simp only [a', v, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  have h₂ : (b' ≫ v) ≫ pullback.fst q y = b ≫ u := by
    simp only [b', v, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  have h₃ : (a' ≫ v) ≫ pullback.snd q y = 𝟙 _ := by
    rw [Category.assoc, show v ≫ pullback.snd q y = pullback.snd p y from pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _
  have h₄ : (b' ≫ v) ≫ pullback.snd q y = 𝟙 _ := by
    rw [Category.assoc, show v ≫ pullback.snd q y = pullback.snd p y from pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _
  constructor
  · intro he
    have eq : a' ≫ v = b' ≫ v :=
      pullback.hom_ext (h₁.trans (he.trans h₂.symm)) (h₃.trans h₄.symm)
    exact congrArg (fun r : _ ⟶ pullback q y => r (IsLocalRing.closedPoint K)) eq
  · intro he
    have eq : a' ≫ v = b' ≫ v := ext_of_apply_closedPoint_eq (pullback.snd q y) h₃ h₄ he
    rw [← h₁, ← h₂, eq]

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev p := (E F s).prestable.projection
local notation "imageCurve" => actualForgetOnlyMarkCanonicalAffineGlued ground (E F s) h
local notation "imageMap" => actualForgetOnlyMarkCanonicalAffineGluedComparison ground (E F s) h
local notation "imageProj" => actualForgetOnlyMarkCanonicalAffineGluedProjection ground (E F s) h

set_option maxRecDepth 5600 in
set_option maxHeartbeats 4000000 in
-- Both tests use the same lifts to the pulled-back marked curve.
include hs in
/-- Expanding any section and then stabilizing after forgetting its new mark
recovers the original family by a unique comparison over the base preserving the section. -/
theorem actualUniversalExpansionComparison_existsUnique :
    ∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = actualUniversalExpansionToOriginal F s ∧
      e.hom ≫ F.prestable.projection = imageProj ∧
      ((E F s).prestable.marks 0 ≫ imageMap) ≫ e.hom = s := by
  apply (actualUniversalExpansionComparison_geometric_iff ground F s hs h).mpr
  intro K _ _ a b hab
  let y := a ≫ p F s
  let _ : CharZero K :=
    actualPointedPrestableGeometricFibre_charZero y (ground ≫ Spec.algebraMap ℚ ℂ)
  have hb : b ≫ p F s = y := hab.symm
  let a' := pullback.lift a (𝟙 _) (show a ≫ p F s = 𝟙 _ ≫ y from (Category.id_comp y).symm)
  let b' := pullback.lift b (𝟙 _) (hb.trans (Category.id_comp y).symm)
  have H := actualUniversalExpansion_field_relation ground F s hs h y
    (a' (IsLocalRing.closedPoint K)) (b' (IsLocalRing.closedPoint K))
  let _ : IsProper imageProj := actualForgetOnlyMarkCanonicalGlued_proper ground (E F s) h
  let _ : IsProper F.prestable.projection := F.prestable.proper
  exact (detect_lift (p F s) imageProj imageMap
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_over ground (E F s) h) y a b rfl hb).trans
    (H.trans (detect_lift (p F s) F.prestable.projection (actualUniversalExpansionToOriginal F s)
      (actualUniversalExpansionToOriginal_over F s hs) y a b rfl hb).symm)

end WP.AlgebraicGeometry.MarkedCurves
