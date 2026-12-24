import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicGroundProjReconstruction

/-! The map from the coefficient extension of the actual stable logarithmic
Proj agrees with both projections of the original Cartesian curve. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem isPullback_after_baseIso {W X V T S : Scheme.{0}}
    {a : W ⟶ X} {b : W ⟶ V} {p : X ⟶ S} {u : V ⟶ S}
    (H : IsPullback a b p u) (c : V ≅ T) (v : T ⟶ S) (h : c.hom ≫ v = u) :
    IsPullback a (b ≫ c.hom) p v :=
  H.of_iso (Iso.refl _) (Iso.refl _) c (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans h.symm)

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    [IsLocallyNoetherian (Spec (CommRingCat.of R))] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (h : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F)

local notation "G" => actualStableLogarithmicFiniteFrameSectionAlgebra_grade F
local notation "GK" => (fun d => Submodule.baseChange K (G d))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R K))

private theorem stableGroundProjRecovery_isPullback :
    IsPullback
      (gradedProjScalarChange (S := K) G ≫
        (actualStableLogarithmicGroundProj_reconstruction F h).hom)
      (gradedProjToCoefficients GK) F.prestable.projection f := by
  refine (gradedProjScalarChange_isPullback_allDegrees (S := K) G).of_iso (Iso.refl _)
    (actualStableLogarithmicGroundProj_reconstruction F h) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) ?_ (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  exact (actualStableLogarithmicGroundProj_reconstruction_over F h).symm

/-- The actual coefficient extension reconstructs the original Cartesian
curve after an affine base change. -/
def actualStableLogarithmicGroundProj_affineRecovery :
    Proj GK ≅ pullback F.prestable.projection f :=
  (stableGroundProjRecovery_isPullback (K := K) F h).isoPullback

/-- The first projection is the original Proj map from scalar extension
followed by actual reconstruction of the unextended curve. -/
theorem actualStableLogarithmicGroundProj_affineRecovery_toSource :
    (actualStableLogarithmicGroundProj_affineRecovery (K := K) F h).hom ≫
        pullback.fst F.prestable.projection f =
      gradedProjScalarChange (S := K) G ≫
        (actualStableLogarithmicGroundProj_reconstruction F h).hom :=
  (stableGroundProjRecovery_isPullback (K := K) F h).isoPullback_hom_fst

/-- The second projection is the actual coefficient morphism on the
scalar-extended logarithmic Proj. -/
theorem actualStableLogarithmicGroundProj_affineRecovery_toBase :
    (actualStableLogarithmicGroundProj_affineRecovery (K := K) F h).hom ≫
        pullback.snd F.prestable.projection f = gradedProjToCoefficients GK :=
  (stableGroundProjRecovery_isPullback (K := K) F h).isoPullback_hom_snd

section AffineCoordinates

variable {T : Scheme.{0}} (v : T ⟶ Spec (CommRingCat.of R))

private def pullbackInAffineCoordinates
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = f) :
    pullback F.prestable.projection f ≅ pullback F.prestable.projection v :=
  (isPullback_after_baseIso (IsPullback.of_hasPullback F.prestable.projection f) c v hc).isoPullback

/-- An affine coordinate isomorphism on the base change identifies
the actual logarithmic Proj with the original Cartesian curve. -/
def actualStableLogarithmicGroundProj_recovery_of_affineCoordinates
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = f) :
    Proj GK ≅ pullback F.prestable.projection v :=
  actualStableLogarithmicGroundProj_affineRecovery (K := K) F h ≪≫
    pullbackInAffineCoordinates F v c hc

/-- The recovered original curve retains its first projection under
the given affine coordinate isomorphism on the base change. -/
theorem actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toSource
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = f) :
    (actualStableLogarithmicGroundProj_recovery_of_affineCoordinates F h v c hc).hom ≫
        pullback.fst F.prestable.projection v =
      gradedProjScalarChange (S := K) G ≫
        (actualStableLogarithmicGroundProj_reconstruction F h).hom := by
  have H : (pullbackInAffineCoordinates F v c hc).hom ≫ pullback.fst F.prestable.projection v =
      pullback.fst F.prestable.projection f :=
    IsPullback.isoPullback_hom_fst
      (isPullback_after_baseIso (IsPullback.of_hasPullback F.prestable.projection f) c v hc)
  unfold actualStableLogarithmicGroundProj_recovery_of_affineCoordinates
  rw [Iso.trans_hom, Category.assoc, H,
    actualStableLogarithmicGroundProj_affineRecovery_toSource]

/-- The recovered curve retains the original affine coordinates
on the second projection. -/
theorem actualStableLogarithmicGroundProj_recovery_of_affineCoordinates_toBase
    (c : Spec (CommRingCat.of K) ≅ T) (hc : c.hom ≫ v = f) :
    (actualStableLogarithmicGroundProj_recovery_of_affineCoordinates F h v c hc).hom ≫
        pullback.snd F.prestable.projection v = gradedProjToCoefficients GK ≫ c.hom := by
  have H : (pullbackInAffineCoordinates F v c hc).hom ≫ pullback.snd F.prestable.projection v =
      pullback.snd F.prestable.projection f ≫ c.hom :=
    IsPullback.isoPullback_hom_snd
      (isPullback_after_baseIso (IsPullback.of_hasPullback F.prestable.projection f) c v hc)
  unfold actualStableLogarithmicGroundProj_recovery_of_affineCoordinates
  rw [Iso.trans_hom, Category.assoc, H, ← Category.assoc,
    actualStableLogarithmicGroundProj_affineRecovery_toBase]

end AffineCoordinates

end WP.AlgebraicGeometry.MarkedCurves
