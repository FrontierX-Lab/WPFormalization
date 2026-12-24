import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainPoint

/-! Essential surjectivity of the actual contraction retaining the point over separated bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection

open StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev W (g : ℕ) := StableCurveWithSection U g
private abbrev M (g : ℕ) := StableMarkedFamilyOver U g 1

variable {g : ℕ} (h : 2 < 2 * g) (F : W g) [F.family.base.IsSeparated]

/-- The actual one-pointed stable expansion over the original base. -/
def expandSection : M g :=
  ⟨F.family.base, F.family.noetherian, F.family.ground,
    actualMarkedFamilyOfUniversalSection F.family.family F.point⟩

private abbrev D := (retainPoint h).obj F.expandSection
private abbrev P (X : W g) := X.family.family.prestable.projection
private abbrev c := (forgetContraction h).app F.expandSection
private abbrev u := actualUniversalExpansionToOriginal F.family.family F.point

private def arrowOnBase {X Y : W g} (e : X.family.base = Y.family.base)
    (a : X.family.family.prestable.curve ⟶ Y.family.family.prestable.curve) [IsIso a]
    (hg : eqToHom e ≫ Y.family.ground = X.family.ground)
    (hp : a ≫ P Y = P X ≫ eqToHom e) (hm : X.point ≫ a = eqToHom e ≫ Y.point) :
    X ⟶ Y :=
  ⟨⟨eqToHom e, a, hg, IsPullback.of_horiz_isIso ⟨hp⟩, fun j => Fin.elim0 j⟩, hm⟩

private theorem compare :
    ∃! e : (D h F).family.family.prestable.curve ≅ F.family.family.prestable.curve,
      c h F ≫ e.hom = u F ∧ e.hom ≫ P F = P (D h F) ∧ (D h F).point ≫ e.hom = F.point :=
  actualUniversalExpansionComparison_existsUnique F.family.ground F.family.family F.point
    F.section_eq h

private abbrev e := (compare h F).exists.choose

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4600000 in
-- Both Cartesian arrows use the same section and the same identified base.
/-- Every such section, even one meeting a node, is in the essential image of
the original functor keeping the contracted point. The base map is the identity. -/
def recoverSection : (retainPoint h).obj F.expandSection ≅ F := by
  let a := e h F
  have hp : a.hom ≫ P F = P (D h F) := (compare h F).exists.choose_spec.2.1
  have hm : (D h F).point ≫ a.hom = F.point := (compare h F).exists.choose_spec.2.2
  have hq : a.inv ≫ P (D h F) = P F := by rw [← hp, Iso.inv_hom_id_assoc]
  have hn : F.point ≫ a.inv = (D h F).point := by
    rw [← hm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨arrowOnBase rfl a.hom (Category.id_comp _)
      (hp.trans (Category.comp_id _).symm) (hm.trans (Category.id_comp _).symm),
    arrowOnBase rfl a.inv (Category.id_comp _)
      (hq.trans (Category.comp_id _).symm) (hn.trans (Category.id_comp _).symm), ?_, ?_⟩
  · exact Subtype.ext (Arrow.ext (Category.id_comp _) a.hom_inv_id)
  · exact Subtype.ext (Arrow.ext (Category.id_comp _) a.inv_hom_id)

theorem recoverSection_base : (F.recoverSection h).hom.val.baseMap = 𝟙 F.family.base := rfl

/-- The isomorphism identifies the functorial contraction with the original
expansion map, so it is determined before passing to isomorphism classes. -/
theorem recoverSection_contraction :
    c h F ≫ (F.recoverSection h).hom.val.totalMap = u F :=
  (compare h F).exists.choose_spec.1

end WP.AlgebraicGeometry.MarkedCurves.StableCurveWithSection
