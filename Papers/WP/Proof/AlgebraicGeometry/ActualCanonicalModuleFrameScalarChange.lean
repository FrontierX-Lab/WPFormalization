import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.Algebra.Category.Ring.Constructions

/-! The normalized affine frame is transported to the actual affine
inverse image of its original open under a change of the relative base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev scalarChangeScheme (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback p (scalarMap R S)

private abbrev scalarChangeToOriginal (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback.fst p (scalarMap R S)

private abbrev scalarChangeProjection (p : X ⟶ Spec (CommRingCat.of R)) (S : Type)
    [CommRing S] [Algebra R S] := pullback.snd p (scalarMap R S)

variable {x : X} (F : ActualRelativeCanonicalModuleFrame p x)

private abbrev changedRing := letI := F.ground; S ⊗[R] F.ring

private def changedChartToOriginal :
    Spec (CommRingCat.of (changedRing (S := S) F)) ⟶ Spec F.ring :=
  letI := F.ground
  Spec.map (CommRingCat.ofHom (algebraMap F.ring (S ⊗[R] F.ring)))

private def changedChartProjection :
    Spec (CommRingCat.of (changedRing (S := S) F)) ⟶ Spec (CommRingCat.of S) :=
  letI := F.ground
  Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] F.ring)))

private theorem changedChart_isPullback :
    IsPullback (changedChartToOriginal (S := S) F) (changedChartProjection (S := S) F)
      (F.toOriginal ≫ p) (scalarMap R S) := by
  let := F.ground
  rw [F.projection_eq]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R S F.ring)).flip

/-- The affine inverse image of the original frame in the actual changed curve. -/
def scalarChangeChart :
    Spec (CommRingCat.of (changedRing (S := S) F)) ⟶ scalarChangeScheme p S :=
  pullback.lift (changedChartToOriginal (S := S) F ≫ F.toOriginal)
    (changedChartProjection (S := S) F) (by rw [Category.assoc]; exact F.changedChart_isPullback.w)

private theorem scalarChangeChart_projection :
    scalarChangeChart (S := S) F ≫ scalarChangeProjection p S =
      changedChartProjection (S := S) F := pullback.lift_snd _ _ _

/-- The transported affine chart has the original scalar-changed
coefficient map as its ground projection. -/
theorem scalarChangeChart_projection_eq :
    letI := F.ground
    scalarChangeChart (S := S) F ≫ scalarChangeProjection p S =
      Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] F.ring))) :=
  scalarChangeChart_projection (S := S) F

private theorem scalarChangeChart_original :
    scalarChangeChart (S := S) F ≫ scalarChangeToOriginal p S =
      changedChartToOriginal (S := S) F ≫ F.toOriginal := pullback.lift_fst _ _ _

/-- The affine inverse-image chart forms the actual cartesian square
with the original scheme and its affine frame. -/
theorem scalarChangeChart_isPullback :
    IsPullback (changedChartToOriginal (S := S) F) (scalarChangeChart (S := S) F)
      F.toOriginal (scalarChangeToOriginal p S) :=
  IsPullback.of_bot ((scalarChangeChart_projection (S := S) F).symm ▸
    changedChart_isPullback (S := S) F) (scalarChangeChart_original (S := S) F).symm
    (IsPullback.of_hasPullback p (scalarMap R S))

instance scalarChangeChart_openImmersion : IsOpenImmersion (scalarChangeChart (S := S) F) :=
  MorphismProperty.of_isPullback (F.scalarChangeChart_isPullback (S := S)) inferInstance

/-- The chart domain is the precise inverse image of the old affine frame open. -/
theorem scalarChangeChart_opensRange :
    (scalarChangeChart (S := S) F).opensRange =
      scalarChangeToOriginal p S ⁻¹ᵁ F.originalOpen := by
  rw [← Scheme.Hom.image_top_eq_opensRange]
  simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (F.scalarChangeChart_isPullback (S := S)) (⊤ : (Spec F.ring).Opens)

/-- Transport the original frame to the changed coefficient module over the
actual inverse-image chart, with its chosen original generator. -/
def scalarChange {y : scalarChangeScheme p S}
    (F : ActualRelativeCanonicalModuleFrame p (scalarChangeToOriginal p S y))
    (L : ActualRelativeAffineCanonicalLine S (changedRing (S := S) F))
    (change : letI := F.ground
      (S ⊗[R] F.ring) ⊗[F.ring] F.line.coefficientModule ≃ₗ[S ⊗[R] F.ring] L.coefficientModule) :
    ActualRelativeCanonicalModuleFrame (scalarChangeProjection p S) y := by
  let := F.ground
  refine
    { ring := CommRingCat.of (S ⊗[R] F.ring)
      ground := inferInstance
      toOriginal := F.scalarChangeChart (S := S)
      openImmersion := inferInstance
      point := ?_
      projection_eq := F.scalarChangeChart_projection (S := S)
      line := L
      frame := ActualRelativeAffineCanonicalLine.extensionFrame F.frame ≪≫ₗ change }
  change y ∈ (F.scalarChangeChart (S := S)).opensRange
  rw [F.scalarChangeChart_opensRange (S := S)]
  exact F.originalOpen_mem

/-- The new genuine frame uses exactly the inverse image of the old open. -/
theorem scalarChange_originalOpen {y : scalarChangeScheme p S}
    (F : ActualRelativeCanonicalModuleFrame p (scalarChangeToOriginal p S y))
    (L : ActualRelativeAffineCanonicalLine S (changedRing (S := S) F))
    (change : letI := F.ground
      (S ⊗[R] F.ring) ⊗[F.ring] F.line.coefficientModule ≃ₗ[S ⊗[R] F.ring] L.coefficientModule) :
    (F.scalarChange L change).originalOpen =
      scalarChangeToOriginal p S ⁻¹ᵁ F.originalOpen :=
  F.scalarChangeChart_opensRange

/-- The original generator of the transported frame is the scalar extension
of the original generator through the chosen comparison. -/
theorem scalarChange_frame_one {y : scalarChangeScheme p S}
    (F : ActualRelativeCanonicalModuleFrame p (scalarChangeToOriginal p S y))
    (L : ActualRelativeAffineCanonicalLine S (changedRing (S := S) F))
    (change : letI := F.ground
      (S ⊗[R] F.ring) ⊗[F.ring] F.line.coefficientModule ≃ₗ[S ⊗[R] F.ring] L.coefficientModule) :
    letI := F.ground
    (F.scalarChange L change).frame 1 = change (1 ⊗ₜ[F.ring] F.frame 1) := by
  let := F.ground
  change change (ActualRelativeAffineCanonicalLine.extensionFrame F.frame 1) =
    change (1 ⊗ₜ[F.ring] F.frame 1)
  rw [ActualRelativeAffineCanonicalLine.extensionFrame_apply]

/-- The ground map from the affine presentation of an actual open is the
same homomorphism as the structure-sheaf ground constants on that open. -/
theorem specPreimage_affineGroundConstants {W : X.Opens} (hW : IsAffineOpen W) :
    Spec.preimage (hW.fromSpec ≫ p) = CurveGenus.affineGroundConstants p W := by
  let hTop := isAffineOpen_top (Spec (CommRingCat.of R))
  have hTopMap : hTop.fromSpec = Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    apply (cancel_mono (Spec (CommRingCat.of R)).toSpecΓ).mp
    rw [hTop.fromSpec_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    simp
  have h : Spec.map (p.appLE ⊤ W (by simp)) ≫ hTop.fromSpec = hW.fromSpec ≫ p :=
    hTop.SpecMap_appLE_fromSpec p hW (by simp)
  rw [hTopMap, ← Spec.map_comp] at h
  rw [← h, Spec.preimage_map]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
