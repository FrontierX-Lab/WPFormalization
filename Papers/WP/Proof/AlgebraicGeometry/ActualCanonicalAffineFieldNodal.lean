import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedFieldNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineProper
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineFlatReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalContraction

/-! The original canonical image over a Noetherian local base has nodal
field fibres prior to passing to any glued model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (l : Fin D.size) : F.prestable.curve.Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(F.prestable.curve, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev q := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (p F) (O F D) (u F D))

private theorem targetComponents (T : Scheme.{0}) [AlgebraicGeometry.IsNoetherian T]
    [ConnectedSpace ↥T] :
    ∃ d : ℕ, Nonempty (Fin (d + 1) ≃ IrreducibleComponent T) := by
  classical
  let I := IrreducibleComponent T
  let : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype I := Fintype.ofFinite I
  let x : T := Classical.choice inferInstance
  obtain ⟨z, hz, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {x} isIrreducible_singleton
  let : Nonempty I := ⟨⟨z, hz⟩⟩
  have hc : 0 < Fintype.card I := Fintype.card_pos
  exact ⟨Fintype.card I - 1,
    ⟨(finCongr (show Fintype.card I - 1 + 1 = Fintype.card I by omega)).trans
      (Fintype.equivFin I).symm⟩⟩

include h

set_option maxRecDepth 5200 in
set_option maxHeartbeats 5200000 in
-- Assemble geometric comparison, dimension and nodality on the actual fibre of the affine model.
/-- The geometric fibres of the relative section ring image have at worst nodes. -/
theorem actualForgetOnlyMarkCanonicalAffine_geometricFibreNodal
    (K : Type) [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    AtWorstNodal (pullback.snd (q F D) y) := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (Spec.algebraMap ℂ R ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (pullback (p F) y) :=
    actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (pullback (p F) y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (pullback.snd (p F) y) := (F.prestable.geometricFibres K y).proper
  let _ : GeometricallyReduced (q F D) := (actualForgetOnlyMarkCanonicalAffine_flatReduced F D h).2
  let _ : IsReduced (pullback (q F D) y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback (q F D) y)
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let t := pullback.snd (q F D) y
  let _ : IsProper t := inferInstanceAs (IsProper (pullback.snd (q F D) y))
  let _ : AlgebraicGeometry.IsNoetherian (pullback (q F D) y) := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian t
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace t }
  obtain ⟨hConn, hDim⟩ := actualForgetOnlyMarkCanonical_localImage_geometricFibre F (O F D)
    D.frame D.covers (fun l => (D.opens l).property) h K y
  let _ : ConnectedSpace ↥(pullback (q F D) y) := hConn
  obtain ⟨_, ⟨e⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  obtain ⟨_, ⟨f⟩⟩ := targetComponents (pullback (q F D) y)
  let B := F.prestable.geometricFibres K y
  exact (ActualUnmarkedFibreComparison.on_original (pullback.snd (p F) y) t
    (actualForgetOnlyMarkCanonicalAffineImage_geometricComparison F D h K y)
    B.nodal B.dimension.le hDim e f).1

/-- Nodal field fibres on the same model by reflection along algebraic closure. -/
theorem actualForgetOnlyMarkCanonicalAffine_fieldNodal : HasActualNodalFieldFibres (q F D) := by
  intro K _ y
  obtain ⟨a, _⟩ := Spec.map_surjective (y ≫ Spec.algebraMap ℂ R)
  let : CharZero K := charZero_of_injective_ringHom a.hom.injective
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let : LocallyOfFinitePresentation (pullback.snd (q F D) y) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  let b := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  exact actualAtWorstNodal_of_algebraicFieldPullback
    (actualFibreFieldProjection_isPullback (L := AlgebraicClosure K) (q F D) y)
    (actualForgetOnlyMarkCanonicalAffine_geometricFibreNodal F D h (AlgebraicClosure K) (b ≫ y))

end WP.AlgebraicGeometry.MarkedCurves
