import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveFinitePresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveFlatAllRings
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCechSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedSmooth
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! Actual prestable invariants of the original short projective family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R)

/-- The original family is geometrically integral over its coefficient scheme. -/
theorem toBase_geometricallyIntegral : GeometricallyIntegral (toBase R A B) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro K _ _ Y fst snd h
  let : IsIntegral (projectiveCurve K (algebraMap R K A) (algebraMap R K B)) :=
    projectiveCurve_isIntegral K _ _
  exact IsIntegral.of_isIso ((projectiveCurveBaseChange R K A B) ≪≫ h.isoPullback.symm).hom

/-- The actual infinity section lands in the original smooth affine neighborhood. -/
def markSmoothSectionNeighbourhood : SmoothSectionNeighbourhood (toBase R A B) (mark R A B) where
  U := Spec (CommRingCat.of (SmoothMarkRing R A B))
  j := smoothMarkIntoCurve R A B
  open_j := smoothMarkIntoCurve_isOpenImmersion R A B
  sectionLift := smoothMarkLift R A B
  factor := smoothMarkLift_factor R A B
  smooth := by
    let : SmoothOfRelativeDimension 1 (smoothMarkIntoCurve R A B ≫ toBase R A B) :=
      smoothMarkIntoCurve_relativeDimensionOne R A B
    exact SmoothOfRelativeDimension.smooth (n := 1) (smoothMarkIntoCurve R A B ≫ toBase R A B)

variable (K : Type) [Field K] [Algebra R K]

private abbrev a := algebraMap R K A
private abbrev b := algebraMap R K B
private abbrev cubicFieldProjection : pullback (toBase R A B)
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ Spec (CommRingCat.of K) :=
  pullback.snd _ _

/-- The original geometric fibre has the native first cohomology of its actual coefficient field. -/
def cubicFieldNativeH1Equiv :
    nativeStructureCohomology (cubicFieldProjection R A B K) 1 ≃ₗ[K] K :=
  (nativeStructureCohomologyIso (toBase K (a R A K) (b R B K)) (cubicFieldProjection R A B K)
    (projectiveCurveBaseChange R K A B) (projectiveCurveBaseChange_toBase R K A B) 1).trans
    (cubicNativeH1EquivCoefficients K (a R A K) (b R B K))

/-- Apart from the nodal condition, the actual Cartesian fibre's invariants
are proved on the same original projective short cubic and its native cohomology. -/
theorem cubicPrestableFieldFibre (hn : AtWorstNodal (toBase K (a R A K) (b R B K))) :
    PrestableFieldFibre (cubicFieldProjection R A B K) 1 where
  proper := by
    have := toBase_isProper R A B
    infer_instance
  dimension := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _
      (projectiveCurveBaseChange R K A B).hom.homeomorph.isHomeomorph]
    exact projectiveCurve_dimension K _ _
  constants := WP.Geometry.GroundSections.constants_bijective_of_iso
    (projectiveCurveBaseChange R K A B).symm
    _ _ (by
      rw [← projectiveCurveBaseChange_toBase R K A B]
      exact (projectiveCurveBaseChange R K A B).inv_hom_id_assoc _)
    (projectiveCurve_integral_groundConstants_bijective K _ _)
  finiteH1 := Module.Finite.equiv (cubicFieldNativeH1Equiv R A B K).symm
  genus := by
    change Module.finrank K (nativeStructureCohomology (cubicFieldProjection R A B K) 1) = 1
    simpa only [Module.finrank_self] using (cubicFieldNativeH1Equiv R A B K).finrank_eq
  nodal := atWorstNodal_transport (projectiveCurveBaseChange R K A B)
    (cubicFieldProjection R A B K) (projectiveCurveBaseChange_toBase R K A B) hn

variable {K}

/-- The original proper short cubic, with its actual section, is a prestable
family once the genuine nodal charts of each geometric field fibre are supplied. -/
def cubicPointedPrestable
    (hn : ∀ (E : Type) [Field E] [Algebra R E],
      AtWorstNodal (toBase E (algebraMap R E A) (algebraMap R E B))) :
    PointedPrestableFamily (Spec (CommRingCat.of R)) 1 1 where
  curve := projectiveCurve R A B
  projection := toBase R A B
  proper := toBase_isProper R A B
  flat := toBase_flat_allRings R A B
  lfp := toBase_locallyOfFinitePresentation R A B
  connected := by
    constructor
    intro E _ y Y fst snd h
    let : IsIntegral Y := (toBase_geometricallyIntegral R A B).geometrically_isIntegral y fst snd h
    exact inferInstance
  reduced := by
    have := toBase_geometricallyIntegral R A B
    infer_instance
  geometricFibres E _ y := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective y
    let : Algebra R E := f.hom.toAlgebra
    exact cubicPrestableFieldFibre R A B E (hn E)
  marks _ := mark R A B
  section_eq _ := mark_section R A B
  disjoint := fun _ _ hij => (hij (Subsingleton.elim _ _)).elim
  smoothMarks _ := markSmoothSectionNeighbourhood R A B

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
