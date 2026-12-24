import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAdjunctionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshResidueUnit
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! Pullback of scalar endomorphisms through the actual internal Hom comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison

namespace Sections

variable {S T : Scheme.{0}} (t : T ⟶ S) {M : S.Modules} {N : T.Modules}
    (a : (Scheme.Modules.pullback t).obj M ≅ N)

private theorem conjugate_identity (U : T.Opens) :
    (homIso T a a).hom.val.app (op U) (𝟙 _) = 𝟙 _ := by
  let F := SheafOfModules.overFunctor T.ringCatSheaf U
  change F.map a.inv ≫ 𝟙 _ ≫ F.map a.hom = 𝟙 _
  rw [Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

theorem scalar_transport :
    (Scheme.Modules.pullback t).map (actualRankOneScalarEnd M) ≫ transport t a a =
      (WP.Geometry.GlobalConormal.unitPullbackIso t).hom ≫ actualRankOneScalarEnd N := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction t
  have hUnit : E.homEquiv _ _ (WP.Geometry.GlobalConormal.unitPullbackIso t).hom =
      evaluation t := Equiv.apply_symm_apply _ _
  apply (E.homEquiv _ _).injective
  rw [transport, CategoryTheory.Adjunction.homEquiv_naturality_left,
    CategoryTheory.Adjunction.homEquiv_naturality_right,
    CategoryTheory.Adjunction.homEquiv_naturality_right, comparison_adjunction, hUnit]
  apply schemeHom_ext_apply
  intro U r
  change Γ(S,U) at r
  change (homIso T a a).hom.val.app (op (t ⁻¹ᵁ U))
      (localPullSection t M M U (r • (𝟙 _ : HomSection S M M U))) =
    t.app U r • (𝟙 _ : HomSection T N N (t ⁻¹ᵁ U))
  rw [localPullSection_smul, localPullSection_id, map_smul, conjugate_identity]

theorem scalar_square (i : homSheaf S M M ≅ unit S) (j : homSheaf T N N ≅ unit T)
    (hi : i.inv = actualRankOneScalarEnd M) (hj : j.inv = actualRankOneScalarEnd N) :
    transport t a a ≫ j.hom = (Scheme.Modules.pullback t).map i.hom ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso t).hom := by
  apply (cancel_epi ((Scheme.Modules.pullback t).map i.inv)).mp
  rw [← Category.assoc, hi, scalar_transport, ← hj, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← hi, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
