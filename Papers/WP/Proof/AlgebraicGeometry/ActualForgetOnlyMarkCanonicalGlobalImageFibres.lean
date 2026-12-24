import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction

/-! Fibres of the actual glued contraction over arbitrary field-valued points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

/-- Each field fibre is the connected image of the corresponding original curve.
Properness of the comparison lifts specialization chains to that curve. -/
theorem actualForgetOnlyMarkCanonicalGlued_geometricFibre
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    ConnectedSpace ↥(pullback (q s F h) y) ∧
      topologicalKrullDim ↥(pullback (q s F h) y) ≤ 1 := by
  obtain ⟨hProper, hSurj⟩ :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective s F h
  let _ : IsProper (c s F h) := hProper
  let _ : Surjective (c s F h) := hSurj
  have hOver : c s F h ≫ q s F h = F.prestable.projection :=
    actualForgetOnlyMarkCanonicalAffineGluedComparison_over s F h
  let e := pullbackRightPullbackFstIso (q s F h) y (c s F h) ≪≫
    pullback.congrHom hOver (rfl : y = y)
  let t := pullback.fst (q s F h) y
  let _ : ConnectedSpace ↥(pullback (c s F h) t) :=
    e.hom.homeomorph.connectedSpace_iff.mpr
      (actualPointedPrestableGeometricFibre_connectedSpace F.prestable y)
  have hDim : topologicalKrullDim ↥(pullback (c s F h) t) ≤ 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact (F.prestable.geometricFibres K y).dimension.le
  let v := pullback.snd (c s F h) t
  let _ : IsProper v := inferInstanceAs (IsProper (pullback.snd (c s F h) t))
  exact ⟨v.surjective.connectedSpace v.continuous,
    actualScheme_dimensionLeOne_of_specializingSurj v v.surjective
      v.isClosedMap.specializingMap hDim⟩

/-- The projection of the original glued image is geometrically connected. -/
theorem actualForgetOnlyMarkCanonicalGlued_geometricallyConnected :
    GeometricallyConnected (q s F h) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  exact (actualForgetOnlyMarkCanonicalGlued_geometricFibre s F h K y).1

end WP.AlgebraicGeometry.MarkedCurves
