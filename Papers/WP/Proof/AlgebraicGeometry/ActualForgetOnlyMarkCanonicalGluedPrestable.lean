import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedProper
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalImageFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualProperReducedCurveNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Native cohomology of the original glued image over arbitrary fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

/-- Finiteness on the original contracted fibre precedes any calculation of its genus
or identification of the singularities of the image. -/
theorem actualForgetOnlyMarkCanonicalGlued_nativeH1_finite
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Module.Finite K (nativeStructureCohomology (pullback.snd (q s F h) y) 1) := by
  let _ : IsProper (q s F h) := actualForgetOnlyMarkCanonicalGlued_proper s F h
  let _ : GeometricallyReduced (q s F h) :=
    (actualForgetOnlyMarkCanonicalGlued_flatReduced s F h).2
  let _ : IsReduced (pullback (q s F h) y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback (q s F h) y)
  exact actualProperReducedCurve_nativeH1_finite (pullback.snd (q s F h) y)
    (actualForgetOnlyMarkCanonicalGlued_geometricFibre s F h K y).2

/-- For the actual contraction it suffices to compare native ranks with the original
family on algebraically closed fields. -/
theorem actualForgetOnlyMarkCanonicalGlued_genus_of_geometricComparison
    (hRank : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ S),
      Module.finrank L (nativeStructureCohomology (pullback.snd (q s F h) z) 1) =
        Module.finrank L (nativeStructureCohomology (pullback.snd F.prestable.projection z) 1))
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Module.finrank K (nativeStructureCohomology (pullback.snd (q s F h) y) 1) = g := by
  let _ : IsProper (q s F h) := actualForgetOnlyMarkCanonicalGlued_proper s F h
  let L := AlgebraicClosure K
  let z := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y
  have hExt := (actualProperFibreGenusData_fieldChange (L := L) (q s F h) y).2
  exact hExt.symm.trans ((hRank L z).trans (F.prestable.geometricFibres L z).genus)

/-- The original glued scheme gives the unmarked prestable family as soon as the
node charts on the fibres and the geometric rank comparison are established. -/
def actualForgetOnlyMarkCanonicalGlued_prestable
    (hNode : HasActualNodalFieldFibres (q s F h))
    (hRank : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ S),
      Module.finrank L (nativeStructureCohomology (pullback.snd (q s F h) z) 1) =
        Module.finrank L (nativeStructureCohomology (pullback.snd F.prestable.projection z) 1)) :
    PointedPrestableFamily S g 0 where
  curve := actualForgetOnlyMarkCanonicalAffineGlued s F h
  projection := q s F h
  proper := actualForgetOnlyMarkCanonicalGlued_proper s F h
  flat := (actualForgetOnlyMarkCanonicalGlued_flatReduced s F h).1
  lfp := actualForgetOnlyMarkCanonicalGlued_lfp s F h
  connected := actualForgetOnlyMarkCanonicalGlued_geometricallyConnected s F h
  reduced := (actualForgetOnlyMarkCanonicalGlued_flatReduced s F h).2
  geometricFibres := by
    intro K _ y
    let _ : IsProper (q s F h) := actualForgetOnlyMarkCanonicalGlued_proper s F h
    let _ : ConnectedSpace ↥(pullback (q s F h) y) :=
      (actualForgetOnlyMarkCanonicalGlued_geometricFibre s F h K y).1
    exact {
      proper := inferInstance
      dimension := actualProperNodalFieldFibre_dimension_eq_one (q s F h) hNode y
      constants := actualForgetOnlyMarkCanonicalGlued_constants s F h K y
      finiteH1 := actualForgetOnlyMarkCanonicalGlued_nativeH1_finite s F h K y
      genus := actualForgetOnlyMarkCanonicalGlued_genus_of_geometricComparison s F h hRank K y
      nodal := hNode K y }
  marks := fun i => Fin.elim0 i
  section_eq := fun i => Fin.elim0 i
  disjoint := by intro i; exact Fin.elim0 i
  smoothMarks := fun i => Fin.elim0 i

end WP.AlgebraicGeometry.MarkedCurves
