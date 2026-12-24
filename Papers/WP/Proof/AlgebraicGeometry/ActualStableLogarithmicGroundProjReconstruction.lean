import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicAffinePositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange

/-! The actual Proj in the original affine ground coordinates
recovers the original stable curve over that same affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev O (i : Fin (C F).size) := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(F.prestable.curve, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j

variable (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

/-- The original stable curve is the Proj of its actual logarithmic
graded algebra over the original affine ground. -/
def actualStableLogarithmicGroundProj_reconstruction :
    Proj (actualStableLogarithmicFiniteFrameSectionAlgebra_grade F) ≅ F.prestable.curve :=
  actualAffineSectionRing_groundProjIso F.prestable.projection (O F) (u F) ≪≫
    (actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover F h).symm

set_option maxHeartbeats 650000 in
-- The two gradings have different coefficient rings on the same section algebra.
/-- The actual Proj recovery over the affine ground has the original
projection of the stable marked family. -/
theorem actualStableLogarithmicGroundProj_reconstruction_over :
    (actualStableLogarithmicGroundProj_reconstruction F h).hom ≫ F.prestable.projection =
      gradedProjToCoefficients (actualStableLogarithmicFiniteFrameSectionAlgebra_grade F) := by
  let e := actualAffineSectionRing_groundProjIso F.prestable.projection (O F) (u F)
  let a := actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover F h
  have ha : a.hom ≫ actualStableLogarithmicFiniteFrameProj_toBase F = F.prestable.projection :=
    actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover_over F h
  have ha' : a.inv ≫ F.prestable.projection = actualStableLogarithmicFiniteFrameProj_toBase F :=
    (congrArg (fun t : F.prestable.curve ⟶ Spec (CommRingCat.of R) => a.inv ≫ t) ha.symm).trans
      (a.inv_hom_id_assoc _)
  change (e.hom ≫ a.inv) ≫ F.prestable.projection = _
  rw [Category.assoc, ha']
  exact actualAffineSectionRing_groundProjIso_toBase F.prestable.projection (O F) (u F)

end WP.AlgebraicGeometry.MarkedCurves
