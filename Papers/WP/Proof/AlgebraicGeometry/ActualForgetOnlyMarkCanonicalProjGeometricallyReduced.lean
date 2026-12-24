import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingHighPieceScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedFieldCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedDensity

/-! The literal original canonical section Proj has reduced fibres over every field. -/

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

set_option maxRecDepth 4200 in
set_option maxHeartbeats 5900000 in
-- Compare every actual field fibre using the same original powered transitions.
/-- Geometric reducedness of the literal canonical section Proj follows from
universal high sections and reducedness of the original nodal fibres. -/
theorem actualForgetOnlyMarkCanonicalSectionProj_geometricallyReduced
    (hRange : 2 < 2 * g) (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) :
    GeometricallyReduced (gradedProjToCoefficients (G F O A)) := by
  obtain ⟨n, hn⟩ := actualForgetOnlyMarkCanonicalPower_universalSections_of_genusAtLeastTwo
    F O A hRange hO hAff
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  have hY : Spec.algebraMap R K = y := Spec.map_preimage y
  rw [← hY]
  let t := Spec.algebraMap R K
  let C := pullback (q F) t
  let a : C ⟶ X F := pullback.fst (q F) t
  let p : C ⟶ Spec (CommRingCat.of K) := pullback.snd (q F) t
  let H : IsPullback a p (q F) t := IsPullback.of_hasPullback (q F) t
  let V (i : Fin m) := a ⁻¹ᵁ O i
  let v := actualZariskiGluedLine_restrictTransition O (u F O A) a
  have hv (i j : Fin m) : IsUnit (v i j) :=
    (actualOpenFrameTransition O A i j).isUnit.map ((a.app (O i ⊓ O j)).hom)
  let _ : IsReduced C := atWorstNodal_isReduced p (F.prestable.geometricFibres K t).nodal
  let _ : IsProper p := (F.prestable.geometricFibres K t).proper
  let _ : IsAffineHom a := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom t)
  let _ : IsSeparated (terminal.from C) := by
    rw [← terminal.comp_from p]
    infer_instance
  let _ : IsClosedImmersion (pullback.diagonal (terminal.from C)) := inferInstance
  let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from C)) := inferInstance
  have hV (i : Fin m) : IsAffineOpen (V i) := (hAff i).preimage a
  have hTop (i : Fin m) : IsAffineOpen ((⊤ : C.Opens) ⊓ V i) := by
    simpa only [top_inf_eq] using hV i
  have hInter (i j : Fin m) : IsAffineOpen ((⊤ : C.Opens) ⊓ (V i ⊓ V j)) := by
    simpa only [top_inf_eq] using @IsAffineOpen.inf C hDiagonal _ _ (hV i) (hV j)
  let _ : IsReduced (Proj (actualZariskiLineSectionRing_grade V v)) :=
    actualZariskiLineSectionProj_isReduced_of_isReduced V v hTop hInter hv
  let _ : IsReduced (Proj (actualAffineSectionRing_grade p V v)) :=
    isReduced_of_isOpenImmersion (actualAffineSectionRing_groundProjIso p V v).hom
  let e := actualAffineSectionProjIsoOfHighPieceScalarChange (q F) p a H O A hO n
    (fun d hd => (hn d hd).2 K C a p H _ (actualZariskiLinePower_pullbackIso O A a hO d))
  exact isReduced_of_isOpenImmersion e.inv

end WP.AlgebraicGeometry.MarkedCurves
