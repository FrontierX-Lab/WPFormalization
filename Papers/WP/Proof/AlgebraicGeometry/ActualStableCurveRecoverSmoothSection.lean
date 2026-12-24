import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveWithSmoothMark
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableFamily

/-! The original smooth section is recovered naturally after marking it and
then forgetting the unique mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection

open StableMarkedFamilyOver

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g) (F : W g)

private abbrev N (X : W g) :=
  SmoothSectionNeighbourhood X.family.family.prestable.projection X.point
private abbrev P (X : W g) := X.family.family.prestable.projection
private abbrev D (hF : N F) := (retainPoint h).obj (F.markSmooth hF)
private abbrev c (hF : N F) := (forgetContraction h).app (F.markSmooth hF)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 3800000 in
-- The empty markings give an injection into the original geometric automorphism group.
/-- The comparison carried by the actual stabilization is invertible. -/
theorem markSmooth_contraction_isIso (hF : N F) : IsIso (c h F hF) := by
  apply actualForgetOnlyMarkCanonicalGlued_isIso_of_unmarkedStable
    F.family.ground (F.markSmooth hF).family h
  intro K _ _ y
  let r := pullback.snd (P F) y
  let A := fibreMarks F.family.family.prestable y
  let B : Fin 0 → (Spec (CommRingCat.of K) ⟶ pullback (P F) y) := Fin.elim0
  let i : MarkedFamilyIso r r B B → MarkedFamilyIso r r A A :=
    fun e => ⟨e.iso, e.hom_over, fun j => Fin.elim0 j⟩
  let _ : Finite (MarkedFamilyIso r r A A) := F.family.family.stable K y
  exact Finite.of_injective i fun _ _ he =>
    MarkedFamilyIso.ext_iso (congrArg (fun e : MarkedFamilyIso r r A A => e.iso) he)

private def arrowOverId {X Y : W g} (e : X.family.base = Y.family.base)
    (a : X.family.family.prestable.curve ⟶ Y.family.family.prestable.curve) [IsIso a]
    (hg : eqToHom e ≫ Y.family.ground = X.family.ground)
    (hp : a ≫ P Y = P X ≫ eqToHom e) (hm : X.point ≫ a = eqToHom e ≫ Y.point) :
    X ⟶ Y :=
  ⟨⟨eqToHom e, a, hg, IsPullback.of_horiz_isIso ⟨hp⟩, fun j => Fin.elim0 j⟩, hm⟩

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4600000 in
-- The inverse comparison must preserve the given section as well as the projection.
/-- The isomorphism remembers the specified section and is over the same base. -/
def recoverSmoothSection (hF : N F) : F ≅ D h F hF := by
  let _ := markSmooth_contraction_isIso h F hF
  have hp : c h F hF ≫ P (D h F hF) = P F :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over F.family.ground
      (F.markSmooth hF).family h
  have hm : F.point ≫ c h F hF = (D h F hF).point := rfl
  have hq : inv (c h F hF) ≫ P F = P (D h F hF) := by
    rw [← hp, IsIso.inv_hom_id_assoc]
  have hn : (D h F hF).point ≫ inv (c h F hF) = F.point := by
    rw [← hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨arrowOverId rfl (c h F hF) (Category.id_comp _)
      (hp.trans (Category.comp_id _).symm) (hm.trans (Category.id_comp _).symm),
    arrowOverId rfl (inv (c h F hF)) (Category.id_comp _)
      (hq.trans (Category.comp_id _).symm) (hn.trans (Category.id_comp _).symm), ?_, ?_⟩
  · exact Subtype.ext (Arrow.ext (Category.id_comp _) (IsIso.hom_inv_id (c h F hF)))
  · exact Subtype.ext (Arrow.ext (Category.id_comp _) (IsIso.inv_hom_id (c h F hF)))

theorem recoverSmoothSection_natural (G : W g) (hF : N F) (hG : N G) (a : F ⟶ G) :
    a ≫ (recoverSmoothSection h G hG).hom =
      (recoverSmoothSection h F hF).hom ≫
        (retainPoint h).map (markSmoothHomEquiv F G hF hG a) := by
  apply Subtype.ext
  exact Arrow.ext ((Category.comp_id a.val.baseMap).trans (Category.id_comp a.val.baseMap).symm)
    ((forgetContraction h).naturality (markSmoothHomEquiv F G hF hG a))

end WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection
