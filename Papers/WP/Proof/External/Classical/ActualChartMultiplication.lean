import Papers.WP.Proof.External.Classical.ActualAffineSectionGeneration

/-! Multiplication by a section in the actual internal Hom description of a line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

def mulSection (p : lineDual L ⟶ unit T) (A : T.Modules) : A ⟶ (N).obj A :=
  (homUnitIso T A).inv ≫ mapHom T (unit T) A p (𝟙 A)

theorem mulSection_apply (p : lineDual L ⟶ unit T) (A : T.Modules)
    (U : T.Opens) (x : Γ(A, U)) :
    Scheme.Modules.Hom.app (mulSection p A) U x =
      p.over U ≫ (unitSectionEquiv T A U).symm x := by
  change p.over U ≫ (unitSectionEquiv T A U).symm x ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem unit_map {A B : T.Modules} (f : A ⟶ B) (U : T.Opens) (x : Γ(A, U)) :
    (unitSectionEquiv T B U).symm (Scheme.Modules.Hom.app f U x) =
      (unitSectionEquiv T A U).symm x ≫ f.over U := by
  apply (unitSectionEquiv T B U).injective
  rw [Equiv.apply_symm_apply]
  exact (congrArg (Scheme.Modules.Hom.app f U)
    ((unitSectionEquiv T A U).apply_symm_apply x)).symm

theorem mulSection_natural (p : lineDual L ⟶ unit T) {A B : T.Modules} (f : A ⟶ B) :
    f ≫ mulSection p B = mulSection p A ≫ (N).map f := by
  ext U x
  change Scheme.Modules.Hom.app (mulSection p B) U (Scheme.Modules.Hom.app f U x) =
    Scheme.Modules.Hom.app (twistMap (lineDual L) f) U
      (Scheme.Modules.Hom.app (mulSection p A) U x)
  rw [mulSection_apply, unit_map, mulSection_apply, twistMap_app, Category.assoc]

theorem mulSection_bijective (p : lineDual L ⟶ unit T) (A : T.Modules)
    (h : p.over U = e.hom) :
    Function.Bijective (Scheme.Modules.Hom.app (mulSection p A) U) := by
  let F := (unitSectionEquiv T A U).symm.trans (Iso.homCongr e.symm (Iso.refl _))
  have hF : (fun x => Scheme.Modules.Hom.app (mulSection p A) U x) = (fun x => F x) := by
    funext x
    rw [mulSection_apply, h]
    change e.hom ≫ _ = e.hom ≫ _ ≫ 𝟙 _
    rw [Category.comp_id]
  exact (congrArg Function.Bijective hF).mpr F.bijective

end WP.NefFoundations.NativeCuts
