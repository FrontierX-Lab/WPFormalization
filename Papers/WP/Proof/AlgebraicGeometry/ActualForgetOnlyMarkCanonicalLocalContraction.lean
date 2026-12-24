import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSectionRingFiniteType
import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts

/-! The original canonical comparison factors through a proper scheme over
the original Noetherian local base. -/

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
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F)
  (fun i j => (actualOpenFrameTransition O A i j).isUnit)
private abbrev b := (a F O A).imageι ≫
  gradedProjToCoefficients (actualAffineSectionRing_grade (p F) O (u F O A))

/-- The full original curve maps properly and surjectively to its
canonical kernel image, and that image is proper over the original base. -/
theorem actualForgetOnlyMarkCanonical_localImage_properSurjective_over
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    let f := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
    IsProper f ∧ Surjective f ∧ f ≫ b F O A = p F ∧ IsProper (b F O A) := by
  obtain ⟨hf, hs, _, hOver, _⟩ :=
    actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F O A hO hAff hRange
  exact ⟨hf, hs, hOver,
    actualForgetOnlyMarkCanonical_generatedImage_isProper_noetherianLocal F O A hRange hO hAff⟩

/-- The original canonical image has connected geometric fibres of dimension at most one. -/
theorem actualForgetOnlyMarkCanonical_localImage_geometricFibre
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    ConnectedSpace ↥(pullback (b F O A) y) ∧
      topologicalKrullDim ↥(pullback (b F O A) y) ≤ 1 := by
  let f := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
  obtain ⟨hProper, hf, hOver, _⟩ :=
    actualForgetOnlyMarkCanonical_localImage_properSurjective_over F O A hO hAff hRange
  let _ : IsProper f := hProper
  let _ : Surjective f := hf
  have hOriginalMap : f ≫ b F O A = p F := hOver
  let e := pullbackRightPullbackFstIso (b F O A) y f ≪≫
    pullback.congrHom hOriginalMap (rfl : y = y)
  let _ : ConnectedSpace ↥(pullback f (pullback.fst (b F O A) y)) :=
    e.hom.homeomorph.connectedSpace_iff.mpr
      (actualPointedPrestableGeometricFibre_connectedSpace F.prestable y)
  let v := pullback.snd f (pullback.fst (b F O A) y)
  have hDim : topologicalKrullDim ↥(pullback f (pullback.fst (b F O A) y)) ≤ 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact (F.prestable.geometricFibres K y).dimension.le
  let _ : IsProper v := inferInstanceAs (IsProper (pullback.snd f (pullback.fst (b F O A) y)))
  exact ⟨v.surjective.connectedSpace v.continuous,
    actualScheme_dimensionLeOne_of_specializingSurj v v.surjective
      v.isClosedMap.specializingMap hDim⟩

/-- The original canonical image is geometrically connected over the same local base. -/
theorem actualForgetOnlyMarkCanonical_localImage_geometricallyConnected
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    GeometricallyConnected (b F O A) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  exact (actualForgetOnlyMarkCanonical_localImage_geometricFibre F O A hO hAff hRange K y).1

end WP.AlgebraicGeometry.MarkedCurves
