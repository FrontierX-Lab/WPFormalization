import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf
import Mathlib.AlgebraicGeometry.Gluing

/-! The actual ideal-dual Proj is unchanged on a locally Cartier open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Z : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (j : Z ⟶ X) [IsOpenImmersion j]

/-- A regular-principal Cartier chart of the actual restricted ideal gives
an unchanged Cartesian chart of the original projectivization. -/
theorem actualIdealDualProj_CartierOpenChart_isIso (V : Z.affineOpens) (r : Γ(Z, V.val))
    (h : (I.comap j).ideal V = Ideal.span {r}) (hr : r ∈ nonZeroDivisorsRight Γ(Z, V.val)) :
    IsIso (pullback.snd (pullback.snd (actualIdealDualRelativeProj_toBase I) j) V.val.ι) := by
  let π := actualIdealDualRelativeProj_toBase I
  let q := pullback.snd π j
  let t := V.val.ι ≫ j
  let U : X.affineOpens := ⟨j ''ᵁ V, V.property.image_of_isOpenImmersion j⟩
  let eK := (j.appIso V.val).symm.commRingCatIsoToRingEquiv
  have hK : I.ideal U = Ideal.span {eK r} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h
    change (I.ideal U).comap eK.toRingHom = Ideal.span {r} at h
    have hm := congrArg (Ideal.map eK.toRingHom) h
    have heK : Function.Surjective eK.toRingHom := eK.surjective
    rw [Ideal.map_comap_of_surjective eK.toRingHom heK (I.ideal U), Ideal.map_span, Set.image_singleton] at hm
    exact hm
  have hrK : eK r ∈ nonZeroDivisorsRight Γ(X, U.val) := by
    intro z hz
    apply eK.symm.injective
    rw [map_zero]
    apply hr (eK.symm z)
    calc
      eK.symm z * r = eK.symm (z * eK r) := by rw [map_mul, RingEquiv.symm_apply_apply]
      _ = 0 := by rw [hz, map_zero]
  have hRange : Set.range t = Set.range U.property.fromSpec := by
    rw [U.property.range_fromSpec]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  let e := IsOpenImmersion.isoOfRangeEq t U.property.fromSpec hRange
  have he : e.hom ≫ U.property.fromSpec = t := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hLocal := actualIdealDualRelativeProj_regularPrincipalChart_isIso I U (eK r) hK hrK
  let z := pullback.map π t π U.property.fromSpec (𝟙 _) e.hom (𝟙 _)
    (by simp) (by rw [Category.comp_id, he])
  have hz : IsIso z := inferInstance
  have hComp : IsIso (z ≫ pullback.snd π U.property.fromSpec) := inferInstance
  have hzSnd : z ≫ pullback.snd π U.property.fromSpec = pullback.snd π t ≫ e.hom :=
    pullback.lift_snd _ _ _
  rw [hzSnd] at hComp
  have hIs : IsIso (pullback.snd π t) := IsIso.of_isIso_comp_right (pullback.snd π t) e.hom
  have hSq := (IsPullback.of_hasPullback q V.val.ι).paste_horiz (IsPullback.of_hasPullback π j)
  have hDone : IsIso (hSq.isoPullback.hom ≫ pullback.snd π t) := inferInstance
  rw [hSq.isoPullback_hom_snd] at hDone
  exact hDone

/-- The projectivization of the unchanged original ideal is an isomorphism
above an actual open where its ideal sheaf is effective Cartier. -/
theorem actualIdealDualProj_CartierOpen_isIso
    (h : ∀ z : Z, ∃ (V : Z.affineOpens) (r : Γ(Z, V.val)),
      z ∈ V.val ∧ (I.comap j).ideal V = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(Z, V.val)) :
    IsIso (pullback.snd (actualIdealDualRelativeProj_toBase I) j) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := MorphismProperty.isomorphisms Scheme)
  intro z
  obtain ⟨V, r, hz, hV, hr⟩ := h z
  let q := pullback.snd (actualIdealDualRelativeProj_toBase I) j
  let e := pullbackRestrictIsoRestrict q V.val
  have hCart : IsIso (e.hom ≫ (q ∣_ V.val)) := by
    rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]
    exact actualIdealDualProj_CartierOpenChart_isIso I j V r hV hr
  exact ⟨V.val, hz, IsIso.of_isIso_comp_left e.hom (q ∣_ V.val)⟩

end WP.AlgebraicGeometry.MarkedCurves
