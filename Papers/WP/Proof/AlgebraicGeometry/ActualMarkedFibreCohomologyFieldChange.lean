import Papers.WP.Proof.AlgebraicGeometry.NativeGroundConstantsFieldChange
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureH1FieldChange
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange

/-! Structural cohomology of the same Cartesian curve fibre after a field extension. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry WP.Geometry.Prestable CurveGenus

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {S X : Scheme.{0}} (a : X ⟶ S) (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev scalarPoint : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

private abbrev sourceFibreGround := pullback.snd a y
private abbrev extendedFibreGround := pullback.snd a (scalarPoint (K := K) (L := L) ≫ y)

/-- The literal extended fibre projects to its original fibre across the given field map. -/
def actualFibreFieldProjection :
    pullback a (scalarPoint (K := K) (L := L) ≫ y) ⟶ pullback a y :=
  (iteratedPullbackIso a y (scalarPoint (K := K) (L := L))).inv ≫
    pullback.fst (sourceFibreGround a y) (scalarPoint (K := K) (L := L))

theorem actualFibreFieldProjection_isPullback :
    IsPullback (actualFibreFieldProjection (L := L) a y) (extendedFibreGround (L := L) a y)
      (sourceFibreGround a y) (scalarPoint (K := K) (L := L)) := by
  let b := scalarPoint (K := K) (L := L)
  let e := iteratedPullbackIso a y b
  refine (IsPullback.of_hasPullback (sourceFibreGround a y) b).of_iso
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change pullback.fst (sourceFibreGround a y) b =
      e.hom ≫ e.inv ≫ pullback.fst (sourceFibreGround a y) b
    rw [Iso.hom_inv_id_assoc]
  · simpa only [Iso.refl_hom, Category.comp_id, e, extendedFibreGround] using
      (iteratedPullbackIso_snd a y b).symm
  · simp
  · simp [b]

/-- The native H¹ of an actual proper marked fibre after extension of its field. -/
def actualProperFibreH1FieldEquiv [IsProper a] :
    (L ⊗[K] nativeStructureCohomology (sourceFibreGround a y) 1) ≃ₗ[L]
      nativeStructureCohomology (extendedFibreGround (L := L) a y) 1 :=
  properNativeStructureH1_fieldChange (actualFibreFieldProjection_isPullback (L := L) a y)

/-- Structural constants on the same actual fibres reflect bijectivity along field extension. -/
theorem actualProperFibreConstants_of_fieldChange [IsProper a]
    (h : Function.Bijective (GroundSections.constants (extendedFibreGround (L := L) a y))) :
    Function.Bijective (GroundSections.constants (sourceFibreGround a y)) :=
  groundConstants_bijective_of_fieldChange (actualFibreFieldProjection_isPullback (L := L) a y) h

/-- Finite-dimensionality and the numerical H¹ dimension on the actual fibres. -/
theorem actualProperFibreGenusData_fieldChange [IsProper a] :
    (Module.Finite L (nativeStructureCohomology (extendedFibreGround (L := L) a y) 1) ↔
      Module.Finite K (nativeStructureCohomology (sourceFibreGround a y) 1)) ∧
    Module.finrank L (nativeStructureCohomology (extendedFibreGround (L := L) a y) 1) =
      Module.finrank K (nativeStructureCohomology (sourceFibreGround a y) 1) := by
  let q := sourceFibreGround a y
  let : IsProper q := inferInstance
  let : CompactSpace ↥(pullback a y) := QuasiCompact.compactSpace_of_compactSpace q
  let : (pullback a y).IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let H := actualFibreFieldProjection_isPullback (L := L) a y
  exact ⟨nativeStructureH1_finite_fieldChange_iff H, nativeStructureH1_finrank_fieldChange H⟩

end WP.AlgebraicGeometry.MarkedCurves
