import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianAffineTrinionMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableFamilyCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionOpenCoverGluing

/-! The marked standard model of an original stable trinion over a
locally Noetherian scheme over the original ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev lineStructure (K : Type) [Field K] :=
  WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K

private theorem exists_actualTrinion_markedIso_of_affine_groundMap (K R : Type)
    [Field K] [CommRing R] [IsNoetherianRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
    (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) :
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructure K) y)
      F.prestable.marks (originalRelativeMark K y)) := by
  let ρ := (Spec.preimage y).hom.comp (Polynomial.evalRingHom (0 : K))
  have hy : basePoint K R ρ = y := by
    rw [basePoint, ← Spec.map_preimage y]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Spec.preimage y).hom ((Polynomial.C r).eval 0) = (Spec.preimage y).hom r
    rw [Polynomial.eval_C]
  obtain ⟨a⟩ := exists_actualTrinion_markedRelativeLineIso_of_affine_noetherian F K ρ
  have a' : MarkedFamilyIso F.prestable.projection
      (pullback.snd (lineStructure K) (basePoint K R ρ)) F.prestable.marks
      (originalRelativeMark K (basePoint K R ρ)) := a
  exact ⟨hy ▸ a'⟩

/-- Over any locally Noetherian scheme over the given field, the original
stable three-pointed rational family is the actual marked relative line. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_locallyNoetherian {S : Scheme.{0}}
    [IsLocallyNoetherian S] (F : PointedRationalStableFamily S 3) (K : Type) [Field K]
    (y : S ⟶ Spec (CommRingCat.of K)) :
    Nonempty (MarkedFamilyIso F.prestable.projection (pullback.snd (lineStructure K) y)
      F.prestable.marks (originalRelativeMark K y)) := by
  let U := S.affineOpenCover
  let p := F.prestable.projection
  let s := F.prestable.marks
  let hs := F.prestable.section_eq
  let q := pullback.snd (lineStructure K) y
  let t := originalRelativeMark K y
  let ht := originalRelativeMark_ground K y
  have hChart (i : U.openCover.I₀) :
      Nonempty (MarkedFamilyIso (pullback.snd p (U.openCover.f i))
        (pullback.snd q (U.openCover.f i))
        (cartesianMarks p (U.openCover.f i) s hs) (cartesianMarks q (U.openCover.f i) t ht)) := by
    have hN : IsLocallyNoetherian (U.openCover.X i) := inferInstance
    have : IsNoetherianRing (U.X i) := isLocallyNoetherian_Spec.mp hN
    let f := U.f i
    let G := cartesianRationalStableFamily F f
    obtain ⟨a⟩ := exists_actualTrinion_markedIso_of_affine_groundMap K (U.X i) G (f ≫ y)
    exact ⟨a.trans (originalRelativeMark_baseChange K y f).symm⟩
  obtain ⟨a, _, _⟩ := actualTrinionMarkedIsomorphism_glue_openCover K y p s hs U.openCover
    (fun i => (hChart i).some)
  exact ⟨a⟩

end WP.AlgebraicGeometry.MarkedCurves
