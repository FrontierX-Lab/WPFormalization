import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The literal restrictions of a stable family to affine opens form a Cartesian
source diagram, and the restriction maps preserve its original marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev hAffine (i : S.affineOpens) : IsAffineOpen i.val := i.property

/-- The actual affine presentation of a base open. -/
abbrev stableAffineOpenBase (i : S.affineOpens) : Spec Γ(S, i.val) ⟶ S :=
  (hAffine i).fromSpec

/-- The original map between affine presentations of nested base opens. -/
abbrev stableAffineOpenBaseMap {i j : S.affineOpens} (a : i ⟶ j) :
    Spec Γ(S, i.val) ⟶ Spec Γ(S, j.val) :=
  Spec.map (S.presheaf.map (homOfLE (leOfHom a)).op)

@[reassoc]
theorem stableAffineOpenBaseMap_fromSpec {i j : S.affineOpens} (a : i ⟶ j) :
    stableAffineOpenBaseMap a ≫ stableAffineOpenBase j = stableAffineOpenBase i :=
  (hAffine j).map_fromSpec (hAffine i) _

instance {i j : S.affineOpens} (a : i ⟶ j) : IsOpenImmersion (stableAffineOpenBaseMap a) := by
  let _ : IsOpenImmersion (stableAffineOpenBaseMap a ≫ stableAffineOpenBase j) := by
    rw [stableAffineOpenBaseMap_fromSpec]
    infer_instance
  exact IsOpenImmersion.of_comp (stableAffineOpenBaseMap a) (stableAffineOpenBase j)

/-- The actual stable source family on a base affine. -/
abbrev stableFamilyAffineOpen (i : S.affineOpens) :
    StableMarkedCurveFamily (Spec Γ(S, i.val)) g n :=
  cartesianStableFamily F (stableAffineOpenBase i)

/-- The original total-space immersion on a base chart. -/
abbrev stableFamilyAffineOpenTotal (i : S.affineOpens) :
    (stableFamilyAffineOpen F i).prestable.curve ⟶ F.prestable.curve :=
  pullback.fst F.prestable.projection (stableAffineOpenBase i)

private abbrev p (i : S.affineOpens) := pullback.snd F.prestable.projection (stableAffineOpenBase i)
private abbrev originalMark (i : S.affineOpens) := cartesianMarks F.prestable.projection
  (stableAffineOpenBase i) F.prestable.marks F.prestable.section_eq

/-- Restrict the actual total curve from one affine base chart to a smaller one. -/
def stableFamilyAffineOpenMap {i j : S.affineOpens} (a : i ⟶ j) :
    (stableFamilyAffineOpen F i).prestable.curve ⟶ (stableFamilyAffineOpen F j).prestable.curve :=
  pullback.lift (stableFamilyAffineOpenTotal F i) (p F i ≫ stableAffineOpenBaseMap a)
    ((pullback.condition (f := F.prestable.projection) (g := stableAffineOpenBase i)).trans
      ((congrArg (p F i ≫ ·) (stableAffineOpenBaseMap_fromSpec a).symm).trans
        (Category.assoc (p F i) (stableAffineOpenBaseMap a) (stableAffineOpenBase j)).symm))

@[reassoc (attr := simp)]
theorem stableFamilyAffineOpenMap_total {i j : S.affineOpens} (a : i ⟶ j) :
    stableFamilyAffineOpenMap F a ≫ stableFamilyAffineOpenTotal F j =
      stableFamilyAffineOpenTotal F i := pullback.lift_fst _ _ _

@[reassoc]
theorem stableFamilyAffineOpenMap_over {i j : S.affineOpens} (a : i ⟶ j) :
    stableFamilyAffineOpenMap F a ≫ p F j = p F i ≫ stableAffineOpenBaseMap a :=
  pullback.lift_snd _ _ _

@[simp]
theorem stableFamilyAffineOpenMap_id (i : S.affineOpens) :
    stableFamilyAffineOpenMap F (𝟙 i) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · change stableFamilyAffineOpenMap F (𝟙 i) ≫ p F i = 𝟙 _ ≫ p F i
    rw [stableFamilyAffineOpenMap_over, Category.id_comp]
    change p F i ≫ Spec.map (S.presheaf.map (𝟙 (op i.val))) = p F i
    simp

@[simp]
theorem stableFamilyAffineOpenMap_comp {i j k : S.affineOpens} (a : i ⟶ j) (b : j ⟶ k) :
    stableFamilyAffineOpenMap F (a ≫ b) =
      stableFamilyAffineOpenMap F a ≫ stableFamilyAffineOpenMap F b := by
  apply pullback.hom_ext
  · simp
  · change stableFamilyAffineOpenMap F (a ≫ b) ≫ p F k =
      (stableFamilyAffineOpenMap F a ≫ stableFamilyAffineOpenMap F b) ≫ p F k
    rw [stableFamilyAffineOpenMap_over, Category.assoc, stableFamilyAffineOpenMap_over,
      stableFamilyAffineOpenMap_over_assoc]
    let g₁ : op k.val ⟶ op j.val := (homOfLE (show j.val ≤ k.val from leOfHom b)).op
    let g₂ : op j.val ⟶ op i.val := (homOfLE (show i.val ≤ j.val from leOfHom a)).op
    let g₃ : op k.val ⟶ op i.val := (homOfLE (show i.val ≤ k.val from leOfHom (a ≫ b))).op
    have hm : S.presheaf.map g₃ = S.presheaf.map g₁ ≫ S.presheaf.map g₂ := by
      rw [show g₃ = g₁ ≫ g₂ from Subsingleton.elim _ _, Functor.map_comp]
    exact congrArg (p F i ≫ ·) ((congrArg Spec.map hm).trans (Spec.map_comp _ _))

/-- The actual transition is Cartesian over the affine ground restriction. -/
theorem stableFamilyAffineOpenMap_cartesian {i j : S.affineOpens} (a : i ⟶ j) :
    IsPullback (stableFamilyAffineOpenMap F a) (p F i) (p F j) (stableAffineOpenBaseMap a) := by
  have H := IsPullback.of_hasPullback F.prestable.projection (stableAffineOpenBase i)
  have h : IsPullback (stableFamilyAffineOpenMap F a ≫ stableFamilyAffineOpenTotal F j)
      (p F i) F.prestable.projection (stableAffineOpenBaseMap a ≫ stableAffineOpenBase j) := by
    rw [stableFamilyAffineOpenMap_total, stableAffineOpenBaseMap_fromSpec]
    exact H
  exact h.of_right (stableFamilyAffineOpenMap_over F a)
    (IsPullback.of_hasPullback F.prestable.projection (stableAffineOpenBase j))

private abbrev iteratedFamily {i j : S.affineOpens} (a : i ⟶ j) :=
  cartesianStableFamily (stableFamilyAffineOpen F j) (stableAffineOpenBaseMap a)

/-- The Cartesian transition identifies the original marked affine family with the
actual pullback of the family on the larger affine. -/
def stableFamilyAffineOpenMarkedRestriction {i j : S.affineOpens} (a : i ⟶ j) :
    MarkedFamilyIso (p F i)
      (iteratedFamily F a).prestable.projection
      (stableFamilyAffineOpen F i).prestable.marks
      (iteratedFamily F a).prestable.marks where
  iso := (stableFamilyAffineOpenMap_cartesian F a).isoPullback
  hom_over := (stableFamilyAffineOpenMap_cartesian F a).isoPullback_hom_snd
  marks m := by
    let P := stableFamilyAffineOpenMap_cartesian F a
    let hs := cartesianMarks_snd F.prestable.projection (stableAffineOpenBase j)
      F.prestable.marks F.prestable.section_eq
    change originalMark F i m ≫ P.isoPullback.hom =
      cartesianMarks (p F j) (stableAffineOpenBaseMap a) (originalMark F j) hs m
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, cartesianMarks_fst]
      apply pullback.hom_ext
      · change (originalMark F i m ≫ stableFamilyAffineOpenMap F a) ≫
          stableFamilyAffineOpenTotal F j =
            (stableAffineOpenBaseMap a ≫ originalMark F j m) ≫ stableFamilyAffineOpenTotal F j
        simp only [Category.assoc, stableFamilyAffineOpenMap_total, stableFamilyAffineOpenTotal,
          originalMark, cartesianMarks_fst, stableAffineOpenBaseMap_fromSpec_assoc]
      · change (originalMark F i m ≫ stableFamilyAffineOpenMap F a) ≫ p F j =
          (stableAffineOpenBaseMap a ≫ originalMark F j m) ≫ p F j
        rw [Category.assoc, stableFamilyAffineOpenMap_over, ← Category.assoc,
          show originalMark F i m ≫ p F i = 𝟙 _ from cartesianMarks_snd _ _ _ _ _,
          Category.id_comp, Category.assoc, hs, Category.comp_id]
    · rw [Category.assoc, P.isoPullback_hom_snd, cartesianMarks_snd]
      exact (cartesianMarks_snd _ _ _ _ _).symm

end WP.AlgebraicGeometry.MarkedCurves
