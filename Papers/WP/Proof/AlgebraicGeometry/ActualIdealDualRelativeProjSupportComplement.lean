import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen

/-! The genuine ideal-dual Proj projection is an isomorphism away from the
support on the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))] (I : X.IdealSheafData)

/-- The literal open complement of the actual defining ideal's support. -/
def markingSupportComplement : X.Opens :=
  ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

/-- The actual projective projection is an isomorphism over the whole
open complement of the defining ideal's support. -/
theorem actualIdealDualRelativeProj_offSupport_isIso :
    IsIso (pullback.snd (actualIdealDualRelativeProj_toBase I) (markingSupportComplement I).ι) := by
  let π := actualIdealDualRelativeProj_toBase I
  let W := markingSupportComplement I
  let q := pullback.snd π W.ι
  let C := W.toScheme.affineCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) C).mpr
  intro i
  let a := C.f i
  let t := a ≫ W.ι
  let U : X.affineOpens := ⟨t.opensRange, isAffineOpen_opensRange t⟩
  let e := t.isoOpensRange ≪≫ U.property.isoSpec
  have ht : e.hom ≫ U.property.fromSpec = t := by
    rw [Iso.trans_hom, Category.assoc, U.property.isoSpec_hom_fromSpec, Scheme.Hom.isoOpensRange_hom_ι]
  have hDisj : Disjoint (I.support : Set X) (U.val : Set X) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, rfl⟩
    exact (a y).property hx
  have hLocal := actualIdealDualRelativeProj_offSupportChart_isIso I U hDisj
  let r := pullback.map π t π U.property.fromSpec (𝟙 _) e.hom (𝟙 _)
    (by simp) (by rw [Category.comp_id, ht])
  have hr : IsIso r := inferInstance
  have hrSnd : IsIso (r ≫ pullback.snd π U.property.fromSpec) := inferInstance
  have H : IsIso (pullback.snd π t) := by
    have hSnd : r ≫ pullback.snd π U.property.fromSpec = pullback.snd π t ≫ e.hom :=
      pullback.lift_snd _ _ _
    rw [hSnd] at hrSnd
    exact IsIso.of_isIso_comp_right (pullback.snd π t) e.hom
  have hSq := (IsPullback.of_hasPullback q a).paste_horiz (IsPullback.of_hasPullback π W.ι)
  have hComp : IsIso (hSq.isoPullback.hom ≫ pullback.snd π t) := inferInstance
  change IsIso (hSq.isoPullback.hom ≫ pullback.snd π t) at hComp
  rw [hSq.isoPullback_hom_snd] at hComp
  exact hComp

end WP.AlgebraicGeometry.MarkedCurves
