import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFiniteFrameProj

/-! The actual logarithmic Proj in the original finite affine frames
commutes with flat affine base change by the same original sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev q := F.prestable.projection
private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev f₁ := pullback.fst (q F) (f (R := R) (K := K))
private abbrev f₂ := pullback.snd (q F) (f (R := R) (K := K))
private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev O (i : Fin (C F).size) := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(F.prestable.curve, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j
private abbrev O' (i : Fin (C F).size) := (f₁ (K := K) F) ⁻¹ᵁ O F i
private abbrev u' (i j : Fin (C F).size) :=
  actualZariskiGluedLine_restrictTransition (O F) (u F) (f₁ (K := K) F) i j
private abbrev A := actualAffineSectionRing_grade (q F) (O F) (u F)
private abbrev B := actualAffineSectionRing_grade (f₂ (K := K) F) (O' (K := K) F) (u' (K := K) F)

/-- The affine inverse-image frames define the actual logarithmic line
of the new stable family. -/
def actualStableLogarithmicFiniteFrameScalarLineIso
    [IsLocallyNoetherian (Spec (CommRingCat.of K))] :
    actualZariskiGluedLine (O' (K := K) F) (u' (K := K) F) ≅
      actualStableCanonicalLogarithmicLine (cartesianStableFamily F (f (R := R) (K := K))) :=
  (actualZariskiGluedLine_pullbackIso (O F) (u F)
    (actualOpenFrameTransition_diagonal (O F) (C F).frame)
    (fun i j k => actualOpenFrameTransition_cocycle (O F) (C F).frame i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
    (f₁ (K := K) F) (C F).covers).symm ≪≫
    (Scheme.Modules.pullback (f₁ (K := K) F)).mapIso
      (actualRankOneCoordinatesIso (O F) (C F).frame (C F).covers).symm ≪≫
    actualStableCanonicalLogarithmicLine_baseChangeIso F (f (R := R) (K := K))

private theorem comparison :
    IsPullback (pullback.fst (gradedProjToCoefficients (A F)) (f (R := R) (K := K)) ≫
        (actualAffineSectionRing_groundProjIso (q F) (O F) (u F)).hom)
      (pullback.snd (gradedProjToCoefficients (A F)) (f (R := R) (K := K)))
      (actualStableLogarithmicFiniteFrameProj_toBase F) (f (R := R) (K := K)) := by
  refine (IsPullback.of_hasPullback (gradedProjToCoefficients (A F)) (f (R := R) (K := K))).of_iso
    (Iso.refl _) (actualAffineSectionRing_groundProjIso (q F) (O F) (u F))
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  exact (actualAffineSectionRing_groundProjIso_toBase (q F) (O F) (u F)).symm

variable [Module.Flat R K]

private def comparisonToGround :
    Proj (B (K := K) F) ≅
      pullback (gradedProjToCoefficients (A F)) (f (R := R) (K := K)) := by
  letI : IsProper (q F) := F.prestable.proper
  exact actualRankOneSectionProjFlatBaseChangeIso (IsPullback.of_hasPullback _ _)
    (O F) (C F).frame (C F).covers

/-- The actual Proj on the inverse-image frames of the base-changed stable
logarithmic line is the flat affine pullback of the original finite-frame Proj. -/
def actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso :
    Proj (B (K := K) F) ≅
      pullback (actualStableLogarithmicFiniteFrameProj_toBase F) (f (R := R) (K := K)) :=
  comparisonToGround (K := K) F ≪≫ (comparison (K := K) F).isoPullback

/-- The comparison is over the actual affine new base. -/
theorem actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso_toBase :
    (actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso (K := K) F).hom ≫
        pullback.snd _ _ = gradedProjToCoefficients (B (K := K) F) := by
  let : IsProper (q F) := F.prestable.proper
  unfold actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso comparisonToGround
  rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd]
  exact actualRankOneSectionProjFlatBaseChangeIso_toBase (IsPullback.of_hasPullback _ _)
    (O F) (C F).frame (C F).covers

section Reconstruction

variable (hAffine : ∀ (d : ℕ), 0 < d → ∀ s : actualStableLogarithmicFinitePowerSections F d,
    IsAffineOpen (actualStableLogarithmicFiniteNonvanishing F s))
  (hcover : actualStableLogarithmicFiniteFrameProj_hasPositiveCover F)

private abbrev reconstruction :=
  actualStableLogarithmicFiniteFrameProj_reconstruction F hAffine hcover

omit [Module.Flat R K] in
private theorem reconstructionPullback :
    IsPullback (f₁ (K := K) F ≫ (reconstruction F hAffine hcover).hom) (f₂ (K := K) F)
      (actualStableLogarithmicFiniteFrameProj_toBase F) (f (R := R) (K := K)) := by
  refine (IsPullback.of_hasPullback (q F) (f (R := R) (K := K))).of_iso
    (Iso.refl _) (reconstruction F hAffine hcover) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) ?_ (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  exact (actualStableLogarithmicFiniteFrameProj_reconstruction_over F hAffine hcover).symm

/-- Reconstruction of the original curve by its logarithmic sections also reconstructs
its original flat base change in the inherited section frames. -/
def actualStableLogarithmicFiniteFrameProjFlatReconstructionIso :
    (cartesianStableFamily F (f (R := R) (K := K))).prestable.curve ≅ Proj (B (K := K) F) :=
  (reconstructionPullback (K := K) F hAffine hcover).isoPullback ≪≫
    (actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso (K := K) F).symm

/-- The reconstructed total scheme is over the original changed-family projection. -/
theorem actualStableLogarithmicFiniteFrameProjFlatReconstructionIso_toBase :
    (actualStableLogarithmicFiniteFrameProjFlatReconstructionIso (K := K) F hAffine hcover).hom ≫
        gradedProjToCoefficients (B (K := K) F) = f₂ (K := K) F := by
  unfold actualStableLogarithmicFiniteFrameProjFlatReconstructionIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ←
    actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso_toBase (K := K) F,
    Iso.inv_hom_id_assoc, IsPullback.isoPullback_hom_snd]

/-- The flat reconstruction commutes with the actual projection to the original curve,
expressed in the original source and target projective coordinates. -/
theorem actualStableLogarithmicFiniteFrameProjFlatReconstructionIso_toSource :
    (actualStableLogarithmicFiniteFrameProjFlatReconstructionIso (K := K) F hAffine hcover).hom ≫
      (actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso (K := K) F).hom ≫
        pullback.fst _ _ = f₁ (K := K) F ≫ (reconstruction F hAffine hcover).hom := by
  unfold actualStableLogarithmicFiniteFrameProjFlatReconstructionIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    IsPullback.isoPullback_hom_fst]

/-- The original ordered marks recover their original projective coordinates
along the same flat base-change comparison. -/
theorem actualStableLogarithmicFiniteFrameProjFlatReconstructionIso_marks (i : Fin n) :
    (cartesianStableFamily F (f (R := R) (K := K))).prestable.marks i ≫
      (actualStableLogarithmicFiniteFrameProjFlatReconstructionIso (K := K) F hAffine hcover).hom ≫
        (actualStableLogarithmicFiniteFrameProjFlatBaseChangeIso (K := K) F).hom ≫
          pullback.fst _ _ =
      f (R := R) (K := K) ≫ F.prestable.marks i ≫ (reconstruction F hAffine hcover).hom := by
  rw [actualStableLogarithmicFiniteFrameProjFlatReconstructionIso_toSource, ← Category.assoc,
    ← Category.assoc (f (R := R) (K := K))]
  exact congrArg (fun t : Spec (CommRingCat.of K) ⟶ F.prestable.curve =>
    t ≫ (reconstruction F hAffine hcover).hom)
    (cartesianMarks_fst (q F) (f (R := R) (K := K))
      F.prestable.marks F.prestable.section_eq i)

end Reconstruction

end WP.AlgebraicGeometry.MarkedCurves
