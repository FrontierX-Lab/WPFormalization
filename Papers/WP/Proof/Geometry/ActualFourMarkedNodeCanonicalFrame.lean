import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalZChart
import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalZDifferentials
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalCanonicalNativeFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalTransportedFrameUnit

/-! The original marked Z chart supplies the genuine nodal relative
canonical frame on its own original affine domain. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open WP.Geometry.ConicNativeExt WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K
private abbrev Z := markedZRing K

local instance : Algebra (S K) (Z K) := (zGround K).toAlgebra

private abbrev canonicalProjection :=
  ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom

private abbrev line : ActualRelativeAffineCanonicalLine (S K) (Z K) :=
  .nodal (S K) (Z K) (markedZCanonicalNodeChart K)

private abbrev affineFrame : Z K ≃ₗ[Z K] (line K).coefficientModule :=
  ((TensorProduct.lid (Z K) (line K).coefficientModule).symm ≪≫ₗ
    actualAffineNodalCanonicalNativeFrame (A := Z K) (markedZCanonicalNodeChart K)).symm

/-- The actual original Z chart is an affine frame of the canonical
module under the same literal marked projection. -/
def actualFourMarkedNodeCanonicalFrame
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedZChart K)) :
    ActualRelativeCanonicalModuleFrame (canonicalProjection K) x where
  ring := CommRingCat.of (Z K)
  ground := (zGround K).toAlgebra
  toOriginal := markedZChart K
  openImmersion := markedZChart_open K
  point := hx
  projection_eq := zGround_original K
  line := line K
  frame := affineFrame K

/-- The ambient `dF ∧ η` convention reverses the ordered node
canonical frame used to read `dx` and `dy`. -/
def actualFourMarkedNodeCanonicalOrientedFrame
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedZChart K)) :
    ActualRelativeCanonicalModuleFrame (canonicalProjection K) x :=
  let F := actualFourMarkedNodeCanonicalFrame K x hx
  { F with frame := (LinearEquiv.neg F.ring : F.ring ≃ₗ[F.ring] F.ring) ≪≫ₗ F.frame }

set_option maxRecDepth 4096 in
private theorem orientedAffineFrame_D (i : Fin 2) :
    ((LinearEquiv.neg (Z K) : Z K ≃ₗ[Z K] Z K) ≪≫ₗ affineFrame K).symm
      ((line K).fundamental (D (S K) (Z K) (zCoordinate K i))) =
        -(![zCoordinate K 0, -zCoordinate K 1] i) := by
  let ω := D (S K) (Z K) (zCoordinate K i)
  let e := TensorProduct.lid (Z K) (line K).coefficientModule
  let c := markedZCanonicalNodeChart K
  change -(actualAffineNodalCanonicalNativeFrame (A := Z K) c
    (e.symm ((line K).fundamental ω))) = _
  have h : e.symm ((line K).fundamental ω) = (line K).extensionFundamental (T := Z K) ω := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun (extensionFundamental_sameRing (line K)) ω).symm
  rw [h, actualAffineNodalCanonicalNativeFrame_fundamental,
    markedZCanonicalNodeDifferential_ordered]

set_option maxRecDepth 4096 in
/-- The oriented original Z frame has coefficients `-x` and `y` on
the two actual normalized coordinate differentials. -/
theorem actualFourMarkedNodeCanonicalOrientedFrame_D (i : Fin 2)
    (x : ProjectiveMarkedSmoothing.Family K) (hx : x ∈ Set.range (markedZChart K)) :
    let F := actualFourMarkedNodeCanonicalOrientedFrame K x hx
    letI : Algebra (S K) F.ring := F.ground
    F.frame.symm (F.line.fundamental (D (S K) (Z K) (zCoordinate K i))) =
      -(![zCoordinate K 0, -zCoordinate K 1] i) :=
  orientedAffineFrame_D K i

end WP.Geometry.GlobalConormal
