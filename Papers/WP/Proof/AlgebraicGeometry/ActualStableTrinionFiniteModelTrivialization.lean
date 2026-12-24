import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionAllFibreFiniteCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualLocallyNoetherianTrinionMarkedIso

/-! A stable finite-coefficient model gives the ordered isomorphism on
its original affine base. Affine comparisons glue on every original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.RelativeP1 WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable (R : Type) [CommRing R] [Algebra ℂ R]

private abbrev groundMap (A : Type) [CommRing A] [Algebra ℂ A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

/-- The literal stable marked finite model provides the actual
trivialization over the original affine base. -/
theorem exists_actualStableTrinion_markedIso_of_finiteCoefficientModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
    (v : Finset R) (G : PointedRationalStableFamily (stageSpec ℂ R v) 3)
    (E : F.prestable.curve ≅ pullback (baseMap ℂ R v) G.prestable.projection)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ =
      baseMap ℂ R v ≫ G.prestable.marks j) :
    Nonempty (MarkedFamilyIso F.prestable.projection
      (pullback.snd (lineStructureMorphism ℂ) (groundMap R)) F.prestable.marks
      (originalRelativeMark ℂ (groundMap R))) := by
  let A := affineFiniteCoefficientAlgebra ℂ R v
  let z := groundMap A
  let u := baseMap ℂ R v
  have _ : IsLocallyNoetherian (stageSpec ℂ R v) :=
    (stageSpec_isNoetherian ℂ R v).toIsLocallyNoetherian
  obtain ⟨a⟩ := exists_actualTrinion_markedRelativeLineIso_of_locallyNoetherian G ℂ z
  let b := actualMarkedIso_from_scalarComparison u G.prestable.projection F.prestable.projection
    E hE F.prestable.marks F.prestable.section_eq G.prestable.marks G.prestable.section_eq hRead
  have hZ : u ≫ z = groundMap R := by
    change Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = _
    rw [← Spec.map_comp]
    rfl
  rw [← hZ]
  exact ⟨b.trans ((a.cartesian u G.prestable.section_eq (originalRelativeMark_ground ℂ z)).trans
    (originalRelativeMark_baseChange ℂ z u))⟩

omit [Algebra ℂ R] in
/-- Affine marked comparisons glue to the original isomorphism on any
complex base scheme, including schemes without a global affine model. -/
theorem exists_actualStableTrinion_markedIso_from_affines
    (hAffine : ∀ (A : Type) [CommRing A]
      (z : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
      (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) 0 3),
      Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) z)
        F.prestable.marks (originalRelativeMark ℂ z)))
    {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 3) :
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructureMorphism ℂ) y)
      F.prestable.marks (originalRelativeMark ℂ y)) := by
  let U := S.affineOpenCover
  let p := F.prestable.projection
  let a := F.prestable.marks
  let ha := F.prestable.section_eq
  let r := pullback.snd (lineStructureMorphism ℂ) y
  let b := originalRelativeMark ℂ y
  let hb := originalRelativeMark_ground ℂ y
  have hChart (i : U.openCover.I₀) :
      Nonempty (MarkedFamilyIso (pullback.snd p (U.openCover.f i))
        (pullback.snd r (U.openCover.f i))
        (cartesianMarks p (U.openCover.f i) a ha) (cartesianMarks r (U.openCover.f i) b hb)) := by
    let f := U.f i
    let G := cartesianStableFamily F f
    obtain ⟨c⟩ := hAffine (U.X i) (f ≫ y) G
    exact ⟨c.trans (originalRelativeMark_baseChange ℂ y f).symm⟩
  obtain ⟨a', _, _⟩ := actualTrinionMarkedIsomorphism_glue_openCover ℂ y p a ha U.openCover
    (fun i ↦ (hChart i).some)
  exact ⟨a'⟩

end WP.AlgebraicGeometry.MarkedCurves
