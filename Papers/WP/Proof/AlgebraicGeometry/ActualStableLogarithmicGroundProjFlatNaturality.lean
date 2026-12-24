import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatIntoFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjAffineRecovery
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicPositiveCoverAffinePullback

/-! The actual flat section-ring equivalence and the actual stable
logarithmic Proj reconstruction induce the same Cartesian comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.Flat R K]
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "changed" => cartesianStableFamily F b
local notation "G" => actualStableLogarithmicFiniteFrameSectionAlgebra_grade F
local notation "GK" => (fun d => Submodule.baseChange K (G d))

/-- The scalar extension and the actual chosen new affine frames
give the graded projective base-change equivalence. -/
def actualStableLogarithmicGroundProj_flatFrameIso :
    Proj GK ≅ Proj (actualStableLogarithmicFiniteFrameSectionAlgebra_grade changed) :=
  projectiveIsoOfDegreeAgreement
    (actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := K) F).toRingEquiv
    (actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange_mem_grade (K := K) F)

private abbrev C {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) :=
  actualStableLogarithmicFiniteFrames E
private abbrev O {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n) (i : Fin (C E).size) :=
  ((C E).opens i).val
private abbrev coeff {S : Type} [CommRing S] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (i j : Fin (C E).size) : Γ(E.prestable.curve, O E i ⊓ O E j) :=
  actualOpenFrameTransition (O E) (C E).frame i j

private theorem positiveCover {S : Type} [CommRing S]
    [IsLocallyNoetherian (Spec (CommRingCat.of S))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover E) :
    actualZariskiLineSectionProj_hasPositiveCover (O E) (coeff E) := by
  intro x
  obtain ⟨d, hd, s, _, hx⟩ := h x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, i, hi⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1300000 in
-- Compare section maps on the two affine atlases to identify the first projection.
/-- The flat frame equivalence followed by original reconstruction
is the literal Cartesian recovery on the original base and total curve. -/
theorem actualStableLogarithmicGroundProj_flatFrameIso_reconstruction
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)
    (h' : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover changed) :
    (actualStableLogarithmicGroundProj_flatFrameIso (K := K) F).hom ≫
        (actualStableLogarithmicGroundProj_reconstruction changed h').hom =
      (actualStableLogarithmicGroundProj_affineRecovery (K := K) F h).hom := by
  let E := changed
  let q := F.prestable.projection
  let p := pullback.snd q b
  let f := pullback.fst q b
  let : IsProper q := F.prestable.proper
  let zF := actualAffineSectionRing_groundProjIso q (O F) (coeff F)
  let zE := actualAffineSectionRing_groundProjIso p (O E) (coeff E)
  let rF := actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover F h
  let rE := actualStableLogarithmicFiniteFrameProj_reconstruction_of_affinePositiveCover E h'
  let cF := actualStableLogarithmicGroundProj_reconstruction F h
  let cE := actualStableLogarithmicGroundProj_reconstruction E h'
  let Q := actualStableLogarithmicGroundProj_flatFrameIso (K := K) F
  let s := gradedProjScalarChange (S := K) G
  let recovery := actualStableLogarithmicGroundProj_affineRecovery (K := K) F h
  let lineIso := actualStableCanonicalLogarithmicLine_baseChangeIso F b
  have hRaw : rE.hom ≫ (Q ≪≫ zE).inv ≫ s ≫ zF.hom = f ≫ rF.hom :=
    actualRankOneSectionProj_comparison_flatIntoFrames q p f (IsPullback.of_hasPullback q b)
      (O F) (C F).frame (O E) (C E).frame lineIso (C F).covers (C E).covers
      (positiveCover F h) (positiveCover E h')
  have hEval : cE.inv ≫ Q.inv ≫ s = f ≫ cF.inv := by
    apply (cancel_mono zF.hom).mp
    change ((rE.hom ≫ zE.inv) ≫ Q.inv ≫ s) ≫ zF.hom = (f ≫ rF.hom ≫ zF.inv) ≫ zF.hom
    have hId : rF.hom ≫ zF.inv ≫ zF.hom = rF.hom :=
      (congrArg (fun t => rF.hom ≫ t) zF.inv_hom_id).trans (Category.comp_id _)
    simp only [Category.assoc]
    rw [hId]
    simpa only [Iso.trans_inv, Category.assoc] using hRaw
  change Q.hom ≫ cE.hom = recovery.hom
  apply pullback.hom_ext
  · have hFirst : recovery.hom ≫ f = s ≫ cF.hom :=
      actualStableLogarithmicGroundProj_affineRecovery_toSource (K := K) F h
    rw [Category.assoc, hFirst]
    apply (cancel_mono cF.inv).mp
    simp only [Category.assoc]
    rw [← hEval, cE.hom_inv_id_assoc, Q.hom_inv_id_assoc, cF.hom_inv_id, Category.comp_id]
  · have hSecond : recovery.hom ≫ p = gradedProjToCoefficients GK :=
      actualStableLogarithmicGroundProj_affineRecovery_toBase (K := K) F h
    have hE : cE.hom ≫ p = gradedProjToCoefficients
        (actualStableLogarithmicFiniteFrameSectionAlgebra_grade E) :=
      actualStableLogarithmicGroundProj_reconstruction_over E h'
    rw [Category.assoc, hE, hSecond]
    exact gradedProjAlgebraEquiv_over
      (actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := K) F)
      (actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange_mem_grade (K := K) F)

end WP.AlgebraicGeometry.MarkedCurves
