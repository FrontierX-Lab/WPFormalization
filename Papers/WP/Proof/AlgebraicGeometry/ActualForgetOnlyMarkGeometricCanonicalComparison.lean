import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedFibreComparison

/-! The geometric canonical Proj compares with both fibres over the original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y
private abbrev Q := F.prestable.geometricFibres K y

variable {m : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev Y := Proj (G F y O A)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 7600000 in
-- Transport the three geometric comparisons while identifying the section rings.
/-- Identify all three geometric invariants on any two presentations of the same
source and canonical image. The target hypotheses come from the actual image. -/
theorem actualForgetOnlyMarkGeometricCanonical_comparison
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    ActualUnmarkedFibreComparison (q F y) (p F y O A) := by
  intro U T _ _ _ _ r t _ _ _ i j hi hj hr hU hT m' n' d d'
  let _ : IsProper (p F y O A) := by rw [← hj]; infer_instance
  let _ : AlgebraicGeometry.IsNoetherian (Y F y O A) := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (p F y O A)
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (p F y O A) }
  let _ : IsReduced (Y F y O A) := isReduced_of_isOpenImmersion j.hom
  let _ : ConnectedSpace ↥(Y F y O A) := j.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  have hDim : topologicalKrullDim (Y F y O A) ≤ 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ j.hom.homeomorph.isHomeomorph).trans_le hT
  let _ : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (X F y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (Q F y).proper
  obtain ⟨_, ⟨e⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  obtain ⟨hN, hRank, _, f, hF⟩ :=
    actualForgetOnlyMarkGeometricCanonical_invariants F y O A e hO hAff hRange hDim
  exact actualUnmarkedStabilityComparison_transport (q F y) (p F y O A) e f r t d d' i j
    hi hj hr hN (Q F y).dimension.le hDim hU hT (hRank.trans (Q F y).genus.symm) hF

/-- Pass to the presentation relative to the coefficient field, keeping the same
structure maps throughout. -/
theorem actualForgetOnlyMarkGeometricAffineCanonical_comparison
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    ActualUnmarkedFibreComparison (q F y)
      (gradedProjToCoefficients (actualAffineSectionRing_grade (q F y) (V F y O) (u F y O A))) := by
  let E := actualAffineSectionRing_groundProjIso (q F y) (V F y O) (u F y O A)
  have h : E.hom ≫ p F y O A =
      gradedProjToCoefficients (actualAffineSectionRing_grade (q F y) (V F y O) (u F y O A)) :=
    actualAffineSectionRing_groundProjIso_toBase (q F y) (V F y O) (u F y O A)
  intro U T _ _ _ _ r t _ _ _ i j hi hj hr hU hT m' n' d d'
  refine actualForgetOnlyMarkGeometricCanonical_comparison F y O A hO hAff hRange
    r t i (E.symm ≪≫ j) hi ?_ hr hU hT d d'
  change (E.inv ≫ j.hom) ≫ t = p F y O A
  rw [Category.assoc, hj, ← h, E.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
