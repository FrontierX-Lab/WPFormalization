import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjReconstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjGroundIso

/-! The comparison of actual stable logarithmic Proj schemes respects the
original isomorphism of the ordered marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

private abbrev C (E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :=
  actualStableLogarithmicFiniteFrames E
private abbrev O (E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin (C E).size) :=
  ((C E).opens i).val
private abbrev coeff (E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (i j : Fin (C E).size) : Γ(E.prestable.curve, O E i ⊓ O E j) :=
  actualOpenFrameTransition (O E) (C E).frame i j

private theorem positiveCover (E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover E) :
    actualZariskiLineSectionProj_hasPositiveCover (O E) (coeff E) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

/-- An original marked-family isomorphism compares its two actual
logarithmic Proj schemes in the original affine coefficient grading. -/
def actualStableLogarithmicGroundProj_markedIso
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :
    Proj (actualStableLogarithmicFiniteFrameSectionAlgebra_grade F) ≅
      Proj (actualStableLogarithmicFiniteFrameSectionAlgebra_grade H) :=
  projectiveIsoOfDegreeAgreement
    (G := actualStableLogarithmicFiniteFrameSectionAlgebra_grade F)
    (H := actualStableLogarithmicFiniteFrameSectionAlgebra_grade H)
    (actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso (F := F) (H := H) a).toRingEquiv
    (actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso_mem_grade (F := F) (H := H) a)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- Compare the identical graded equivalences in the ground and top-section coordinates.
/-- The forward graded Proj isomorphism induces the original marked
curve isomorphism after the respective actual reconstructions. -/
theorem actualStableLogarithmicGroundProj_markedIso_naturality
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks)
    (hF : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)
    (hH : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover H) :
    (actualStableLogarithmicGroundProj_markedIso (F := F) (H := H) a).hom ≫
      (actualStableLogarithmicGroundProj_reconstruction H hH).hom =
    (actualStableLogarithmicGroundProj_reconstruction F hF).hom ≫ a.iso.inv := by
  let f := a.iso.hom
  let : IsIso f := inferInstanceAs (IsIso a.iso.hom)
  let cF := actualStableLogarithmicGroundProj_reconstruction F hF
  let cH := actualStableLogarithmicGroundProj_reconstruction H hH
  let Q := actualStableLogarithmicGroundProj_markedIso (F := F) (H := H) a
  let L := actualStableCanonicalLogarithmicLine_familyIso a
  have hSpec : cH.inv ≫ Q.inv = f ≫ cF.inv := by
    let zF := actualAffineSectionRing_groundProjIso F.prestable.projection (O F) (coeff F)
    let zH := actualAffineSectionRing_groundProjIso H.prestable.projection (O H) (coeff H)
    let rF := actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover F hF
    let rH := actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover H hH
    change (rH.hom ≫ zH.inv) ≫ Q.inv = f ≫ rF.hom ≫ zF.inv
    rw [Category.assoc]
    exact actualRankOneSectionProj_comparison_groundIsoOfTotalIso
      F.prestable.projection H.prestable.projection (O F) (C F).frame (O H) (C H).frame
      f L (C F).covers (C H).covers a.hom_over (positiveCover F hF) (positiveCover H hH)
  have hIso : cH.symm ≪≫ Q.symm = a.iso ≪≫ cF.symm := Iso.ext hSpec
  exact congrArg Iso.inv hIso

end WP.AlgebraicGeometry.MarkedCurves
