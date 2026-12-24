import Papers.WP.Proof.AlgebraicGeometry.ActualFractionFieldAffineLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! Spreading affineness of the generic fibre to one nonempty principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (B K : Type) [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of B)) [QuasiCompact p] [QuasiSeparated p]

/-- A quasi-compact quasi-separated model with affine generic fibre
is affine over some nonempty principal localization of the original base. -/
theorem exists_actualAffine_over_fractionLocalization
    (h : IsAffine (pullback (Spec.algebraMap B K) p)) :
    ∃ a : B, a ≠ 0 ∧ IsAffine (pullback (Spec.algebraMap B (Localization.Away a)) p) := by
  let D := (actualFractionLocalizationRingDiagram B).op ⋙ Scheme.Spec
  let t := actualFractionLocalizationSchemeBase B
  let c := actualFractionLocalizationSchemeCone B K
  let q := Spec.algebraMap B K
  have hc : IsLimit c := actualFractionLocalizationSchemeCone_isLimit B K
  have hq : ∀ i, c.π.app i ≫ t.app i = q := actualFractionLocalizationSchemeCone_base B K
  have _ {i j : (FractionLocalizationIndex B)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := by
    change IsAffineHom (Spec.map ((actualFractionLocalizationRingDiagram B).map v.unop))
    infer_instance
  have _ (i : (FractionLocalizationIndex B)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (FractionLocalizationStage B i.unop)))
    infer_instance
  let A := actualBaseChangedAffineTransitionDiagram D t p
  let E := actualBaseChangedAffineTransitionCone D t p c q hq
  have he : IsLimit E := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  have _ (i : (FractionLocalizationIndex B)ᵒᵖ) : CompactSpace ↥(A.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  have _ (i : (FractionLocalizationIndex B)ᵒᵖ) : QuasiSeparatedSpace ↥(A.obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (t.app i) p)
  let _ : IsAffine E.pt := h
  obtain ⟨i, hi⟩ := Scheme.exists_isAffine_of_isLimit A E he
  exact ⟨fractionLocalizationDenominator B i.unop,
    fractionLocalizationDenominator_ne_zero B i.unop, hi⟩

/-- Same criterion with the model projection first in the pullback. -/
theorem exists_actualAffine_over_principalOpen
    (h : IsAffine (pullback p (Spec.algebraMap B K))) :
    ∃ a : B, a ≠ 0 ∧ IsAffine (pullback p (Spec.algebraMap B (Localization.Away a))) := by
  obtain ⟨a, ha, hi⟩ := exists_actualAffine_over_fractionLocalization B K p
    (IsAffine.of_isIso (pullbackSymmetry _ _).hom)
  exact ⟨a, ha, IsAffine.of_isIso (pullbackSymmetry _ _).hom⟩

end WP.AlgebraicGeometry.MarkedCurves
