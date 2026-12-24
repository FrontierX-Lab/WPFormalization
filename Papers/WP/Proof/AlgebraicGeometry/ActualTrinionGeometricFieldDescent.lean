import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalRelativeTrinionFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionLocalTrivializationDescent
import Mathlib.FieldTheory.AlgebraicClosure

/-! Classification of the actual algebraically closed geometric fibres
implies the component criterion on every original field fibre over a
complex base, via faithfully flat descent of marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Once the actual geometric fibres over algebraically closed fields are
identified, the ordered trivializations descend to every field of definition. -/
theorem geometricComponentStable_of_actualTrinion_algClosedFibreIso {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of ℂ)) (F : PointedPrestableFamily S 0 3)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (z : Spec (CommRingCat.of L) ⟶ S),
      Nonempty (MarkedFamilyIso (pullback.snd F.projection z) (lineStructureMorphism L)
        (WP.Geometry.ComponentStability.fibreMarks F L z) (specialPoint L))) :
    GeometricComponentStable F := by
  intro K _ z
  let L := AlgebraicClosure K
  let u := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let p := pullback.snd F.projection z
  let s := WP.Geometry.ComponentStability.fibreMarks F K z
  let hs := cartesianMarks_snd F.projection z F.marks F.section_eq
  let G := originalRelativeTrinionRationalStableFamily (z ≫ y)
  let b := (h L (u ≫ z)).some
  let c := (actualGenusZeroTrinionFibre_markedIso_unique G L u).default
  let E := iteratedCartesianMarkedIso F.projection z u F.marks F.section_eq
  obtain ⟨a, _, _⟩ := actualTrinionMarkedIsomorphism_descend_fpqc ℂ (z ≫ y) p s hs u
    (E.trans (b.trans c.symm))
  let H := originalRelativeTrinionRationalStableFamily y
  let N := originalRelativeMark_baseChange ℂ y z
  have hRelative := rationalComponentStable_transport K N.iso _ _ N.marks _ _ N.hom_over
    (H.componentStable K z)
  exact rationalComponentStable_transport K a.symm.iso _ _ a.symm.marks _ _
    a.symm.hom_over hRelative

end WP.AlgebraicGeometry.MarkedCurves
