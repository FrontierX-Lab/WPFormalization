import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalSectionExpansionOverBase
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalMarkedSmoothSectionIso
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalSectionEffectiveEpi

/-! Smooth sections give the unchanged curve with its original chosen point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0)

private abbrev p := F.prestable.projection
private abbrev v := (stableUnpointedSmoothOpen F).ι

/-- The contraction stays invertible along every test of the smooth-point open. -/
theorem actualPullbackUniversalSectionContraction_smoothLift_isIso
    {T : Scheme.{0}} (a : T ⟶ StableUnpointedSmoothLocus F) :
    IsIso (actualPullbackUniversalSectionContraction F (a ≫ v F)) := by
  let e := iteratedPullbackIso (p F) (p F) (v F)
  let _ : IsIso (actualPullbackUniversalSectionContraction F (v F) ≫ e.hom) :=
    actualUniversalSectionContraction_smoothOpen_isIso F
  have h : IsIso (actualPullbackUniversalSectionContraction F (v F)) :=
    IsIso.of_isIso_comp_right _ e.hom
  have H := actualPullbackUniversalSectionContraction_iterated_isPullback F (v F) a
  exact H.isIso_snd_of_isIso h

variable (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S)
    (hsm : ∀ x, s x ∈ stableUnpointedSmoothOpen F)

include hs hsm in
/-- A section with image in the relative smooth locus needs no expansion. -/
theorem actualUniversalExpansionToOriginal_smooth_isIso :
    IsIso (actualUniversalExpansionToOriginal F s) := by
  obtain ⟨a, ⟨ha, _⟩, _⟩ := stableUnpointedSmoothMark_factors F (𝟙 S) s hs hsm
  let _ : IsIso (actualPullbackUniversalSectionContraction F s) := by
    rw [← ha]
    exact actualPullbackUniversalSectionContraction_smoothLift_isIso F a
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  rw [actualUniversalExpansionToOriginal, actualUniversalSectionContraction]
  infer_instance

private def pointedOriginal : PointedPrestableFamily S g 1 where
  curve := F.prestable.curve
  projection := F.prestable.projection
  proper := F.prestable.proper
  flat := F.prestable.flat
  lfp := F.prestable.lfp
  connected := F.prestable.connected
  reduced := F.prestable.reduced
  geometricFibres := F.prestable.geometricFibres
  marks _ := s
  section_eq _ := hs
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim
  smoothMarks _ := by
    have hr : Set.range s ⊆ Set.range (stableUnpointedSmoothOpen F).ι := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨s x, hsm x⟩, rfl⟩
    exact {
      U := StableUnpointedSmoothLocus F
      j := (stableUnpointedSmoothOpen F).ι
      open_j := inferInstance
      sectionLift := IsOpenImmersion.lift (stableUnpointedSmoothOpen F).ι s hr
      factor := IsOpenImmersion.lift_fac _ _ hr
      smooth := inferInstanceAs (Smooth (stableUnpointedSmoothProjection F)) }

/-- Mark the unchanged original curve at the selected smooth section. -/
def actualMarkedOriginalAtSmoothSection : StableMarkedCurveFamily S g 1 where
  prestable := pointedOriginal F s hs hsm
  stable K _ _ y := by
    let P := pointedOriginal F s hs hsm
    let q := pullback.snd F.prestable.projection y
    let A := MarkedFamilyIso q q (fibreMarks P y) (fibreMarks P y)
    let B := MarkedFamilyIso q q (fibreMarks F.prestable y) (fibreMarks F.prestable y)
    let forget : A → B := fun t => ⟨t.iso, t.hom_over, fun j => Fin.elim0 j⟩
    let _ : Finite B := F.stable K y
    exact Finite.of_injective forget fun _ _ h =>
      MarkedFamilyIso.ext_iso (congrArg (fun t : B => t.iso) h)

/-- Over the original base the actual contraction is an isomorphism of marked families. -/
def actualUniversalExpansionSmoothSectionIso :
    actualMarkedFamilyOfUniversalSection F s ≅ actualMarkedOriginalAtSmoothSection F s hs hsm := by
  let _ : IsIso (actualUniversalExpansionToOriginal F s) :=
    actualUniversalExpansionToOriginal_smooth_isIso F s hs hsm
  let e : actualMarkedFamilyOfUniversalSection F s ⟶
      actualMarkedOriginalAtSmoothSection F s hs hsm := {
    iso := asIso (actualUniversalExpansionToOriginal F s)
    hom_over := actualUniversalExpansionToOriginal_over F s hs
    marks := by
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact actualUniversalExpansionToOriginal_mark F s }
  exact asIso e

/-- The isomorphism uses the given contraction on total spaces. -/
theorem actualUniversalExpansionSmoothSectionIso_hom :
    (actualUniversalExpansionSmoothSectionIso F s hs hsm).hom.iso.hom =
      actualUniversalExpansionToOriginal F s := rfl

omit [IsLocallyNoetherian S] [S.IsSeparated] in
/-- The chosen point of the target is the original section itself. -/
theorem actualMarkedOriginalAtSmoothSection_mark :
    (actualMarkedOriginalAtSmoothSection F s hs hsm).prestable.marks 0 = s := rfl

end WP.AlgebraicGeometry.MarkedCurves
