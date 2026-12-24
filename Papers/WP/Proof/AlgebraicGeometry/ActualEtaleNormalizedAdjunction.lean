import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeNormalizedBranchCharts

/-! The native line on the actual affine étale node, pulled back to a
genuine normalized branch, is the Hom of its actual conductor into
its original smooth differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra Polynomial KaehlerDifferential TensorProduct
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]

private abbrev A := NodeTensor.CoordinateRing K (0 : K)
private abbrev R := CoordinateRing K
private abbrev P := Polynomial K
private abbrev B := T ⊗[R K] BranchProduct K
private abbrev W (right : Bool) := actualEtaleNodePolynomialBranchRing K T right
private abbrev E := actualUniversalNodeNativeAdjunction K (0 : K)

private def zeroChart : A K ≃ₐ[K] R K :=
  Ideal.quotientEquivAlgOfEq K (by simp [NodeTensor.equationIdeal, NodeTensor.equation, nodeIdeal])

/-- The original affine node algebra transported along the quotient
identification with the literal zero-parameter smoothing. -/
abbrev actualEtaleNodeZeroAdjunctionAlgebra : Algebra (A K) T :=
  ((algebraMap (R K) T).comp (zeroChart K).toRingHom).toAlgebra

/-- The original field action on the actual étale node ring. -/
abbrev actualEtaleNodeGroundAlgebra : Algebra K T :=
  ((algebraMap (R K) T).comp (algebraMap K (R K))).toAlgebra

/-- The ground field on the actual étale node chart factors through
its genuine zero-parameter node algebra. -/
theorem actualEtaleNodeGround_tower :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    IsScalarTower K (A K) T := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  apply IsScalarTower.of_algebraMap_eq
  intro k
  exact congrArg (algebraMap (R K) T) ((zeroChart K).commutes k).symm

/-- The actual original affine étale node is étale over the literal
zero-parameter smoothing quotient. -/
theorem actualEtaleNodeZeroAdjunction_etale [Algebra.Etale (R K) T] :
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    Algebra.Etale (A K) T := by
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  exact RingHom.etale_algebraMap.mp (RingHom.Etale.stableUnderComposition _
    _ (RingHom.Etale.of_bijective (zeroChart K).bijective)
    (RingHom.etale_algebraMap.mpr inferInstance))

private abbrev projectedPolynomialAlgebra (right : Bool) : Algebra (R K) (P K) :=
  (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra

private abbrev normalizedGroundAlgebra (right : Bool) : Algebra K (W K T right) :=
  letI := actualEtaleNodePolynomialBranchAlgebra K T right
  ((algebraMap (P K) (W K T right)).comp (algebraMap K (P K))).toAlgebra

private theorem normalizedGroundPolynomialTower (right : Bool) :
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    letI := normalizedGroundAlgebra K T right
    IsScalarTower K (P K) (W K T right) := by
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := normalizedGroundAlgebra K T right
  exact IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

/-- The original affine étale chart action on its normalized polynomial branch. -/
abbrev actualEtaleNodeBranchChartAlgebra (right : Bool) : Algebra T (W K T right) :=
  letI := projectedPolynomialAlgebra K right
  Algebra.TensorProduct.leftAlgebra

private abbrev normalizedAdjunctionAlgebra (right : Bool) : Algebra (A K) (W K T right) :=
  letI := actualEtaleNodePolynomialBranchAlgebra K T right
  ((algebraMap (P K) (W K T right)).comp
    (actualSplitNodeToPolynomialBranch K right).toRingHom).toAlgebra

private theorem normalizedAdjunction_coefficient (right : Bool) (a : A K) :
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualEtaleNodeBranchChartAlgebra K T right
    letI := normalizedAdjunctionAlgebra K T right
    algebraMap (A K) (W K T right) a =
      algebraMap T (W K T right) (algebraMap (A K) T a) := by
  let _ := projectedPolynomialAlgebra K right
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := actualEtaleNodeBranchChartAlgebra K T right
  let _ := normalizedAdjunctionAlgebra K T right
  have hPoly : actualSplitNodeToPolynomialBranch K right a =
      algebraMap (R K) (P K) (zeroChart K a) := by
    cases right <;> rfl
  change (1 : T) ⊗ₜ[R K] actualSplitNodeToPolynomialBranch K right a =
    algebraMap (R K) T (zeroChart K a) ⊗ₜ[R K] (1 : P K)
  rw [hPoly, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

/-- The true conductor on the selected normalized branch chart. -/
abbrev actualEtaleNodeBranchConductor (right : Bool) : Ideal (W K T right) :=
  (conductor T (0 : B K T)).map (actualEtaleNodePolynomialBranchRingMap K T right)

/-- The genuine original relative differentials on the selected smooth branch. -/
abbrev actualEtaleNodeBranchDifferentials (right : Bool) :
    letI := normalizedGroundAlgebra K T right
    Type :=
  letI := normalizedGroundAlgebra K T right
  Ω[W K T right⁄K]

set_option maxHeartbeats 1800000 in
-- Use the exact source tower and replace the coordinate ideal by the original conductor.
/-- The native adjunction of the actual original affine node, pulled
to a genuine open branch of its normalization, is the logarithmic
Hom for the literal original conductor and regular branch differentials. -/
def actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine
    [Algebra.Etale (R K) T] (right : Bool) :
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualEtaleNodeBranchChartAlgebra K T right
    W K T right ⊗[T] (T ⊗[A K] E K) ≃ₗ[W K T right]
      (actualEtaleNodeBranchConductor K T right →ₗ[W K T right]
        actualEtaleNodeBranchDifferentials K T right) := by
  letI := actualEtaleNodeZeroAdjunctionAlgebra K T
  letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  letI := actualEtaleNodeBranchChartAlgebra K T right
  letI := actualEtaleNodePolynomialBranchAlgebra K T right
  letI := normalizedGroundAlgebra K T right
  letI := normalizedGroundPolynomialTower K T right
  letI := actualEtaleNodePolynomialBranch_etale K T right
  letI := normalizedAdjunctionAlgebra K T right
  let C := W K T right
  let J : Ideal C := Ideal.span {algebraMap (P K) C X}
  let hJ : actualEtaleNodeBranchConductor K T right = J :=
    actualEtaleNodePolynomialBranch_conductor_eq_span K T right
  exact
    AlgebraTensorModule.congr (LinearEquiv.refl C C) (actualEtaleNodeAdjunctionFrame K 0 T).symm ≪≫ₗ
    AlgebraTensorModule.rid T C C ≪≫ₗ
    actualEtaleNodeAdjunctionFrame K 0 C ≪≫ₗ
    actualSplitNodeAdjunction_toNormalizedBranchLogarithmicLine K C right ≪≫ₗ
    LinearEquiv.congrLeft (actualEtaleNodeBranchDifferentials K T right) C
      (LinearEquiv.ofEq (J : Submodule C C)
        (actualEtaleNodeBranchConductor K T right : Submodule C C) hJ.symm)

/-- The literal original branch coordinate as an element of the
actual normalized conductor. -/
def actualEtaleNodeBranchConductorGenerator [Module.Flat (R K) T] (right : Bool) :
    actualEtaleNodeBranchConductor K T right := by
  letI := actualEtaleNodePolynomialBranchAlgebra K T right
  use algebraMap (P K) (W K T right) X
  rw [actualEtaleNodeBranchConductor, actualEtaleNodePolynomialBranch_conductor_eq_span]
  exact Ideal.subset_span (Set.mem_singleton _)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1900000 in
-- Evaluate the actual frames with the literal branch generator and transport its true membership.
/-- The normalized branch comparison takes the original adjunction
generator to the signed derivative of the actual conductor generator. -/
theorem actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine_coefficient
    [Algebra.Etale (R K) T] (right : Bool) (a : A K) :
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualEtaleNodeBranchChartAlgebra K T right
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    letI := normalizedGroundAlgebra K T right
    letI := normalizedAdjunctionAlgebra K T right
    actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine K T right
      ((1 : W K T right) ⊗ₜ[T] ((1 : T) ⊗ₜ[A K] actualUniversalNodeNativeAdjunctionFrame K 0 a))
      (actualEtaleNodeBranchConductorGenerator K T right) =
        (if right then -(algebraMap (A K) (W K T right) a) else algebraMap (A K) (W K T right) a) •
          D K (W K T right) (algebraMap (P K) (W K T right) X) := by
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let _ := actualEtaleNodeBranchChartAlgebra K T right
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := normalizedGroundAlgebra K T right
  let _ := normalizedGroundPolynomialTower K T right
  let _ := actualEtaleNodePolynomialBranch_etale K T right
  let _ := normalizedAdjunctionAlgebra K T right
  let C := W K T right
  let J : Ideal C := Ideal.span {algebraMap (P K) C X}
  let w : J := ⟨algebraMap (P K) C X, Ideal.subset_span (Set.mem_singleton _)⟩
  let hJ : actualEtaleNodeBranchConductor K T right = J :=
    actualEtaleNodePolynomialBranch_conductor_eq_span K T right
  let e := LinearEquiv.ofEq (J : Submodule C C)
    (actualEtaleNodeBranchConductor K T right : Submodule C C) hJ.symm
  have he : e.symm (actualEtaleNodeBranchConductorGenerator K T right) = w := by
    apply Subtype.ext
    rfl
  have ht : (actualEtaleNodeAdjunctionFrame K 0 T).symm
      ((1 : T) ⊗ₜ[A K] actualUniversalNodeNativeAdjunctionFrame K 0 a) =
        algebraMap (A K) T a := by
    rw [← actualEtaleNodeAdjunctionFrame_algebraMap, LinearEquiv.symm_apply_apply]
  change actualSplitNodeAdjunction_toNormalizedBranchLogarithmicLine K C right
      (actualEtaleNodeAdjunctionFrame K 0 C
        (AlgebraTensorModule.rid T C C
          (AlgebraTensorModule.congr (LinearEquiv.refl C C)
            (actualEtaleNodeAdjunctionFrame K 0 T).symm
            ((1 : C) ⊗ₜ[T] ((1 : T) ⊗ₜ[A K] actualUniversalNodeNativeAdjunctionFrame K 0 a)))))
      (e.symm (actualEtaleNodeBranchConductorGenerator K T right)) = _
  rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, ht, AlgebraTensorModule.rid_tmul,
    ← Algebra.algebraMap_eq_smul_one, ← normalizedAdjunction_coefficient K T right,
    actualEtaleNodeAdjunctionFrame_algebraMap, he]
  exact actualSplitNodeAdjunction_toNormalizedBranchLogarithmicLine_coefficient K C right a

private theorem actualEtaleNodeBranchGroundTower (right : Bool) :
    @IsScalarTower K T (W K T right) (actualEtaleNodeGroundAlgebra K T).toSMul
      (actualEtaleNodeBranchChartAlgebra K T right).toSMul
      (normalizedGroundAlgebra K T right).toSMul := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualEtaleNodeGround_tower K T
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := actualEtaleNodeBranchChartAlgebra K T right
  let _ := normalizedGroundAlgebra K T right
  let _ := normalizedAdjunctionAlgebra K T right
  apply IsScalarTower.of_algebraMap_eq (R := K) (S := T) (A := W K T right)
  intro k
  have h := normalizedAdjunction_coefficient K T right (algebraMap K (A K) k)
  change algebraMap (P K) (W K T right)
      (actualSplitNodeToPolynomialBranch K right (algebraMap K (A K) k)) =
    algebraMap T (W K T right) (algebraMap (A K) T (algebraMap K (A K) k)) at h
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply K (A K) T] at h
  exact h

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
-- Test the true original chart differential on an input of its literal zero-parameter node.
/-- On the genuine node's original generators the normalized line
comparison sends the actual étale fundamental differential to the
regular differential included into the true conductor Hom. -/
theorem actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine_D
    [Algebra.Etale (R K) T] (right : Bool) (a : A K) :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualEtaleNodeGround_tower K T
    letI := actualEtaleNodeZeroAdjunction_etale K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := actualEtaleNodeBranchChartAlgebra K T right
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    letI := normalizedGroundAlgebra K T right
    actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine K T right
      ((1 : W K T right) ⊗ₜ[T] actualEtaleNodeFundamentalDifferential K 0 T
        (D K T (algebraMap (A K) T a)))
      (actualEtaleNodeBranchConductorGenerator K T right) =
        algebraMap (P K) (W K T right) X • D K (W K T right)
          (algebraMap T (W K T right) (algebraMap (A K) T a)) := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualEtaleNodeGround_tower K T
  let _ := actualEtaleNodeZeroAdjunction_etale K T
  let _ := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let _ := actualEtaleNodeBranchChartAlgebra K T right
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := normalizedGroundAlgebra K T right
  let _ := normalizedGroundPolynomialTower K T right
  let _ := actualEtaleNodePolynomialBranch_etale K T right
  let _ := normalizedAdjunctionAlgebra K T right
  let C := W K T right
  rw [actualEtaleNodeFundamentalDifferential_D]
  let c := (actualUniversalNodeNativeAdjunctionFrame K 0).symm
    (actualNodeFundamentalDifferential K 0 (D K (A K) a))
  have hc : actualUniversalNodeNativeAdjunctionFrame K 0 c =
      actualNodeFundamentalDifferential K 0 (D K (A K) a) :=
    (actualUniversalNodeNativeAdjunctionFrame K 0).apply_symm_apply _
  rw [← hc, actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine_coefficient]
  have h := actualSplitNodeAdjunction_toNormalizedBranchLogarithmicLine_fundamental
    K C right (D K (A K) a)
  rw [KaehlerDifferential.map_D, ← hc,
    actualSplitNodeAdjunction_toNormalizedBranchLogarithmicLine_coefficient] at h
  rw [← normalizedAdjunction_coefficient K T right]
  exact h

/-- The actual original field action on the genuine normalized
polynomial branch obtained by the literal tensor map. -/
abbrev actualEtaleNodeBranchGroundAlgebra (right : Bool) : Algebra K (W K T right) :=
  normalizedGroundAlgebra K T right

/-- The actual chart-to-branch morphism retains the original field
action of the genuine node chart. -/
theorem actualEtaleNodeBranchOverGround (right : Bool) :
    @IsScalarTower K T (W K T right) (actualEtaleNodeGroundAlgebra K T).toSMul
      (actualEtaleNodeBranchChartAlgebra K T right).toSMul
      (actualEtaleNodeBranchGroundAlgebra K T right).toSMul :=
  actualEtaleNodeBranchGroundTower K T right

end WP.AlgebraicGeometry.MarkedCurves
