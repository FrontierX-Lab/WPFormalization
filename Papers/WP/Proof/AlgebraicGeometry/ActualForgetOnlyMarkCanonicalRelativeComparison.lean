import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingHighPieceScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalComparison

/-! Both field fibres of the relative section Proj comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev G := actualAffineSectionRing_grade (q F) O (u F O A)
private abbrev base := gradedProjToCoefficients (G F O A)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 6200000 in
-- Compare the original high powers over the same field point and retain both projections.
/-- High powers identify the coefficient-relative canonical Proj on the field
with the fibre of the relative canonical Proj, preserving the source as well. -/
theorem actualForgetOnlyMarkCanonicalSectionProj_geometricFibre_comparison
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    ActualUnmarkedFibreComparison (pullback.snd (q F) y) (pullback.snd (base F O A) y) := by
  obtain ⟨n, hn⟩ := actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo
    F O A hRange hO hAff
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  have hY : Spec.algebraMap R K = y := Spec.map_preimage y
  rw [← hY]
  let t := Spec.algebraMap R K
  let C := pullback (q F) t
  let a : C ⟶ X F := pullback.fst (q F) t
  let p : C ⟶ Spec (CommRingCat.of K) := pullback.snd (q F) t
  let H : IsPullback a p (q F) t := IsPullback.of_hasPullback (q F) t
  let e := actualAffineSectionProjIsoOfHighPieceScalarChange (q F) p a H O A hO n
    (fun d hd => (hn d hd).2 K C a p H _ (actualZariskiLinePower_pullbackIso O A a hO d))
  have he := actualAffineSectionProjIsoOfHighPieceScalarChange_toBase (q F) p a H O A hO n
    (fun d hd => (hn d hd).2 K C a p H _ (actualZariskiLinePower_pullbackIso O A a hO d))
  intro U T _ _ _ _ r t' _ _ _ i' j' hi hj hr hU hT m' n' d d'
  refine actualForgetOnlyMarkGeometricAffineCanonical_comparison F t O A hO hAff hRange
    r t' i' (e ≪≫ j') hi ?_ hr hU hT d d'
  change (e.hom ≫ j'.hom) ≫ t' = _
  rw [Category.assoc, hj]
  exact he

end WP.AlgebraicGeometry.MarkedCurves
