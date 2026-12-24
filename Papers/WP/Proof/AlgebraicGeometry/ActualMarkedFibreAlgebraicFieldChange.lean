import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreCohomologyFieldChange
import Papers.WP.Proof.AlgebraicGeometry.IntegralSchemeFibreDimension
import Mathlib.RingTheory.Algebraic.Integral

/-! Geometric dimension and the cohomological genus on the original fibres. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry WP.Geometry.Prestable CurveGenus

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
variable {S X : Scheme.{0}} (a : X ⟶ S) (y : Spec (CommRingCat.of K) ⟶ S)

/-- The actual fibre dimensions agree after an algebraic change of the ground field. -/
theorem actualFibreDimension_algebraicFieldChange :
    topologicalKrullDim ↥(pullback a (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) =
      topologicalKrullDim ↥(pullback a y) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hb : IsIntegralHom b := (IsIntegralHom.SpecMap_iff).mpr
    (algebraMap_isIntegral_iff.mpr
      (Algebra.isAlgebraic_iff_isIntegral.mp (inferInstance : Algebra.IsAlgebraic K L)))
  have hs : Surjective b := ⟨fun z =>
    ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  let g := actualFibreFieldProjection (L := L) a y
  let H := actualFibreFieldProjection_isPullback (L := L) a y
  have hg : IsIntegralHom g := MorphismProperty.of_isPullback H.flip hb
  have hgs : Surjective g := MorphismProperty.of_isPullback H.flip hs
  exact topologicalKrullDim_eq_of_integral_surjective g

/-- The actual field fibre over the original field inherits the prestable
curve data from an algebraic extension once its own local nodal charts are known. -/
theorem prestableFieldFibre_of_algebraicFieldChange [IsProper a] {genus : ℕ}
    (h : PrestableFieldFibre
      (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) genus)
    (hNodal : AtWorstNodal (pullback.snd a y)) :
    PrestableFieldFibre (pullback.snd a y) genus := by
  let hH1 := actualProperFibreGenusData_fieldChange (L := L) a y
  exact {
    proper := inferInstance
    dimension := (actualFibreDimension_algebraicFieldChange (L := L) a y).symm.trans h.dimension
    constants := actualProperFibreConstants_of_fieldChange (L := L) a y h.constants
    finiteH1 := hH1.1.mp h.finiteH1
    genus := hH1.2.symm.trans h.genus
    nodal := hNodal }

end WP.AlgebraicGeometry.MarkedCurves
