import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionStableFamily
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! The standard stable algebraic trinion commutes with actual base change,
preserving all of its original, ordered sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def reindexTrinionPullbackIso {S T : Scheme.{0}}
    (u : S ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ)
    (v : T ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ) (f : T ⟶ S)
    (h : f ≫ u = v) :
    pullback (familyProjection ℂ u) f ≅ BaseChangedFamily ℂ v :=
  (iteratedPullbackIso (ProjectiveMarkedSmoothing.structureMorphism ℂ) u f).trans
    (pullback.congrHom rfl h)

@[reassoc] private theorem reindexTrinionPullbackIso_fst {S T : Scheme.{0}}
    (u : S ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ)
    (v : T ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ) (f : T ⟶ S) (h : f ≫ u = v) :
    (reindexTrinionPullbackIso u v f h).hom ≫ familyToOriginal ℂ v =
      pullback.fst (familyProjection ℂ u) f ≫ familyToOriginal ℂ u := by
  subst v
  simp [reindexTrinionPullbackIso, familyToOriginal, familyProjection, iteratedPullbackIso_fst]

private theorem reindexTrinionPullbackIso_snd {S T : Scheme.{0}}
    (u : S ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ)
    (v : T ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ) (f : T ⟶ S) (h : f ≫ u = v) :
    (reindexTrinionPullbackIso u v f h).hom ≫ familyProjection ℂ v =
      pullback.snd (familyProjection ℂ u) f := by
  subst v
  simp [reindexTrinionPullbackIso, familyProjection, iteratedPullbackIso_snd]

private def reindexTrinionMarkedFamilyIso {S T : Scheme.{0}}
    (u : S ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ)
    (v : T ⟶ ProjectiveMarkedSmoothing.OpenBase ℂ) (f : T ⟶ S) (h : f ≫ u = v)
    (e : Fin 3 ↪ Fin 4) :
    MarkedFamilyIso (pullback.snd (familyProjection ℂ u) f) (familyProjection ℂ v)
      (cartesianMarks (familyProjection ℂ u) f (familyMark ℂ u ∘ e)
        (fun i => familyMark_section ℂ u (e i))) (familyMark ℂ v ∘ e) := by
  refine ⟨reindexTrinionPullbackIso u v f h, reindexTrinionPullbackIso_snd u v f h, ?_⟩
  intro j
  apply pullback.hom_ext
  · change (_ ≫ (reindexTrinionPullbackIso u v f h).hom) ≫ familyToOriginal ℂ v =
      familyMark ℂ v (e j) ≫ familyToOriginal ℂ v
    rw [Category.assoc, reindexTrinionPullbackIso_fst, ← Category.assoc, cartesianMarks_fst,
      Function.comp_apply, Category.assoc, familyMark_toOriginal, familyMark_toOriginal,
      ← Category.assoc, h]
  · change (_ ≫ (reindexTrinionPullbackIso u v f h).hom) ≫ familyProjection ℂ v =
      familyMark ℂ v (e j) ≫ familyProjection ℂ v
    rw [Category.assoc, reindexTrinionPullbackIso_snd, cartesianMarks_snd, familyMark_section]

/-- The original stable standard trinion pulls back along every morphism
of complex bases, with its three original marks. -/
def complexTrinionStableFamilyBaseChange {S T : Scheme.{0}}
    (q : S ⟶ Spec (CommRingCat.of ℂ)) (f : T ⟶ S) :
    cartesianStableFamily (complexTrinionStableFamily q) f ≅
      complexTrinionStableFamily (f ≫ q) := by
  let A := cartesianStableFamily (complexTrinionStableFamily q) f
  let B := complexTrinionStableFamily (f ≫ q)
  let h : MarkedFamilyIso A.prestable.projection B.prestable.projection
      A.prestable.marks B.prestable.marks := by
    refine reindexTrinionMarkedFamilyIso _ _ f ?_ ((2 : Fin 4).succAboveEmb)
    exact (Category.assoc f q _).symm
  refine ⟨h,h.symm, ?_, ?_⟩
  · exact MarkedFamilyIso.ext_iso (Iso.ext h.iso.hom_inv_id)
  · exact MarkedFamilyIso.ext_iso (Iso.ext h.iso.inv_hom_id)

/-- Every standard complex trinion is a pullback of the genuine
three-marked object over the ground field. -/
def complexTrinionStableFamilyFromPoint {S : Scheme.{0}}
    (q : S ⟶ Spec (CommRingCat.of ℂ)) :
    cartesianStableFamily (complexTrinionStableFamily (𝟙 (Spec (CommRingCat.of ℂ)))) q ≅
      complexTrinionStableFamily q :=
  (complexTrinionStableFamilyBaseChange (𝟙 _) q).trans
    (eqToIso (congrArg complexTrinionStableFamily (Category.comp_id q)))

end WP.AlgebraicGeometry.MarkedCurves
