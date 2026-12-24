import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldLift
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry

/-! The labelled algebraic re-marking of the same old and degree-one
opened deck groups keeps each non-target terminal peripheral generator.
It replaces the target by the literal length-`L` matrix. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening

/-- The faithful finite word coordinates give an actual group
isomorphism from the original old deck to its degree-one opening. -/
def openingDeckMarking {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {H : HolonomyRegularity D} (d : ℝ) (hd : 0 ≤ d) :
    Deck (actualGroup D H) ≃* Deck (openingFoldSurfaceGroup D d hd) :=
  (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D).symm).trans
    ((MonoidHom.ofInjective (openingFoldHom_injective D (show (0:ℝ) ≤ 0 from le_rfl))).symm.trans
      (MonoidHom.ofInjective (openingFoldHom_injective D hd)))

private theorem openingDeckMarking_on_old_fold {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D)
    (d : ℝ) (hd : 0 ≤ d) (v : OpeningFoldIndex t) (b : Deck (actualGroup D H))
    (hb : (b:PSL2) = foldGenerator D v.val) :
    (openingDeckMarking D (H:=H) d hd b : PSL2) = openingFoldGenerator D d v := by
  have h0 : (openingFoldHom D 0).range = Deck (actualGroup D H) :=
    openingFoldGroup_zero_eq_old_holonomy D
  let e := MonoidHom.ofInjective (openingFoldHom_injective D (show (0:ℝ) ≤ 0 from le_rfl))
  have he : b = MulEquiv.subgroupCongr h0 (e (FreeGroup.of v)) := by
    apply Subtype.ext
    change (b:PSL2) = openingFoldHom D 0 (FreeGroup.of v)
    rw [hb]
    simpa [openingFoldHom] using (openingFoldGenerator_zero D v).symm
  rw [he]
  have hs : (MulEquiv.subgroupCongr h0.symm)
      (MulEquiv.subgroupCongr h0 (e (FreeGroup.of v))) = e (FreeGroup.of v) := by
    apply Subtype.ext
    rfl
  change openingFoldHom D d (e.symm ((MulEquiv.subgroupCongr h0.symm)
    (MulEquiv.subgroupCongr h0 (e (FreeGroup.of v))))) = _
  rw [hs,e.symm_apply_apply]
  simp [openingFoldHom]

/-- The actual old finite dictionary labels determine every non-origin
peripheral of this same opened representation. Only target label zero
changes; the other labelled terminal matrices stay literal. -/
theorem actual_opening_nonorigin_labelled_generators {t : FiniteTree}
    (R : FiniteRealization t) (d : ℝ) (hd : 0 ≤ d) (j : Fin (t.1.numLeaves+1)) :
    let i : Fin (t.1.numLeaves+2) := ⟨j.val,by omega⟩
    let p := R.cusps.peripheral.generator i
    (openingDeckMarking R.geometry.atlas d hd p : PSL2) =
      (if j = 0 then QuotientGroup.mk (openingMatrix d) else (p:PSL2)) := by
  intro i p
  let D := R.geometry.atlas
  have hRead := openingDeckMarking_on_old_fold D R.geometry.holonomy d hd
    (R.leafLabels j) p (R.leaf_generator j)
  rw [hRead]
  by_cases hj : j = 0
  · rw [ite_eq_left hj,openingFoldGenerator,ite_eq_left (hj.symm ▸ R.rootLabel)]
  · have hv : (R.leafLabels j).val ≠ rootVertex _ := by
      intro h
      apply hj (R.leafLabels.injective (Subtype.ext (h.trans R.rootLabel.symm)))
    rw [ite_eq_right hj,openingFoldGenerator,ite_eq_right hv]
    exact (R.leaf_generator j).symm

/-- The unchanged marked cusps of the original finite sample are
parabolic in the actual positive group. The origin is a separate
cycle of the developed polygon. -/
theorem actual_opening_retained_leaf_label_parabolic {t : FiniteTree}
    (R : FiniteRealization t) (d : ℝ) (hd : 0 ≤ d) (j : Fin (t.1.numLeaves+1)) (hj : j ≠ 0) :
    let i : Fin (t.1.numLeaves+2) := ⟨j.val,by omega⟩
    IsParabolicPSL (openingDeckMarking R.geometry.atlas d hd (R.cusps.peripheral.generator i) : PSL2) := by
  intro i
  rw [actual_opening_nonorigin_labelled_generators R d hd j,ite_eq_right hj]
  exact R.cusps.peripheral.parabolic i

/-- The marked target of the literal positive group is axial with its
prescribed physical length. These are two of the mixed marked-slice
conditions on the single canonical algebraic marking. -/
theorem actual_opening_target_label_axial_length {t : FiniteTree}
    (R : FiniteRealization t) {L : ℝ} (hL : 0 < L) :
    let d := openingStrength L
    let p : PSL2 := openingDeckMarking R.geometry.atlas d (openingStrength_pos hL).le
      (R.cusps.peripheral.generator 0)
    IsAxial p ∧ physicalLength p = L := by
  intro d p
  have h := actual_opening_nonorigin_labelled_generators R d (openingStrength_pos hL).le 0
  change p = QuotientGroup.mk (openingMatrix d) at h
  rw [h]
  exact ⟨(isAxial_mk_iff _).mpr (openingMatrix_hyperbolic (openingStrength_pos hL)),
    openingMatrix_translationLength hL⟩

end WP.V5.Brownian.BC.OpeningHead
