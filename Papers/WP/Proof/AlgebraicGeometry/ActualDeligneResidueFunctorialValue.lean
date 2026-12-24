import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneInducedNatural

/-! The scalar on the section is functorial for maps preserving the residue. -/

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

variable {R D : Type} [CommRing R] [CommRing D]
theorem maps_value
    {M : (Spec (CommRingCat.of R)).Modules} {N : (Spec (CommRingCat.of D)).Modules}
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (a : (Scheme.Modules.pullback t).obj M ⟶ N)
    (u : M ⟶ unit (Spec (CommRingCat.of R))) (v : N ⟶ unit (Spec (CommRingCat.of D)))
    (h : a ≫ v = (Scheme.Modules.pullback t).map u ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso t).hom)
    (z : Γ(M,⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of D)).hom (v.app ⊤ (send t a (U := ⊤) (V := ⊤) le_rfl z)) =
      Spec.preimage t ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (u.app ⊤ z)) := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction t
  have hUnit : E.homEquiv _ _ (WP.Geometry.GlobalConormal.unitPullbackIso t).hom =
      evaluation t := Equiv.apply_symm_apply _ _
  have he := congrArg (E.homEquiv _ _) h
  rw [CategoryTheory.Adjunction.homEquiv_naturality_right,
    CategoryTheory.Adjunction.homEquiv_naturality_left, hUnit] at he
  have ha : v.app ⊤ ((E.homEquiv _ _ a).app ⊤ z) =
      t.appTop (u.app ⊤ z) :=
    congrArg (fun w : M ⟶ (Scheme.Modules.pushforward t).obj (unit (Spec (CommRingCat.of D))) =>
      w.app ⊤ z) he
  have hh : send t a (U := ⊤) (V := ⊤) le_rfl z = (E.homEquiv _ _ a).app ⊤ z := by
    exact openModuleRestriction_refl N _
  have hγ := Scheme.ΓSpecIso_naturality (Spec.preimage t)
  change (Spec.map (Spec.preimage t)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).hom =
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ Spec.preimage t at hγ
  rw [Spec.map_preimage] at hγ
  rw [hh, ha]
  exact ConcreteCategory.congr_hom hγ _

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
