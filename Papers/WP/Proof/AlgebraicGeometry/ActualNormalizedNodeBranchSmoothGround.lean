import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEtaleBranchConductorEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineCotangentAtlas

/-! The original normalized étale branch retains the actual field
ground, and every actual affine étale refinement of it is smooth
of relative dimension one over that original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.AlgebraicGeometry
open WP.Geometry.ScalarFibreGeometry
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K A T : Type) [Field K] [CommRing A] [CommRing T] [Algebra K A] [Algebra A T]
  [Algebra (CoordinateRing K) T]

private abbrev scalar (B C : Type) [CommRing B] [CommRing C] [Algebra B C] :=
  Spec.map (CommRingCat.ofHom (algebraMap B C))

set_option maxHeartbeats 950000 in
-- Recover the literal affine ground maps from the equality of the actual Spec chart compositions.
/-- The genuine original affine node chart has the exact field tower
read from its original common étale scheme diagram. -/
theorem actualAffineNodeChart_originalGroundTower
    (h : scalar A T ≫ scalar K A = scalar (CoordinateRing K) T ≫ nodeGround K) :
    let _ := actualEtaleNodeGroundAlgebra K T
    IsScalarTower K A T := by
  let _ := actualEtaleNodeGroundAlgebra K T
  have h0 : scalar A T ≫ scalar K A = scalar K T := by
    rw [h, nodeGround, ← Spec.map_comp]
    rfl
  rw [← Spec.map_comp] at h0
  have h1 := Spec.map_injective h0
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (ConcreteCategory.congr_hom h1 x).symm

variable [Algebra.Etale (CoordinateRing K) T] (r : Bool)
private abbrev W := actualEtaleNodePolynomialBranchRing K T r

set_option maxHeartbeats 1100000 in
-- The genuine polynomial branch map is étale, and the original polynomial ground is smooth of dimension one.
/-- The actual affine branch is smooth of relative dimension one over
the same original field governing the exact original node. -/
theorem actualEtaleNodeBranch_smoothOfRelativeDimension :
    let _ := actualEtaleNodeBranchGroundAlgebra K T r
    SmoothOfRelativeDimension 1 (scalar K (W K T r)) := by
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  let f := scalar (Polynomial K) (W K T r)
  let p := scalar K (Polynomial K)
  have hE : Etale f :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let _ := (Etale.iff_smoothOfRelativeDimension_zero _).mp hE
  let _ : SmoothOfRelativeDimension 1 p := polynomialGround_relativeDimension_one K
  have hComp : f ≫ p = scalar K (W K T r) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (W K T r))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = _
    rw [← Spec.map_comp]
    rfl
  change SmoothOfRelativeDimension 1 (scalar K (W K T r))
  rw [← hComp]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (f ≫ p))

variable (S : Type) [CommRing S] [Algebra (W K T r) S] [Algebra.Etale (W K T r) S] [Algebra K S]

set_option maxHeartbeats 1200000 in
-- Paste the original étale branch extension with the exact field algebra tower.
/-- Any actual affine étale refinement of the genuine normalized
branch is smooth of relative dimension one over the original field. -/
theorem actualEtaleNodeBranchRefinement_smoothOfRelativeDimension
    (h : let _ := actualEtaleNodeBranchGroundAlgebra K T r; IsScalarTower K (W K T r) S) :
    SmoothOfRelativeDimension 1 (scalar K S) := by
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := h
  let B := W K T r
  let f := scalar B S
  let p := scalar K B
  have hE : Etale f :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let _ := (Etale.iff_smoothOfRelativeDimension_zero _).mp hE
  let _ : SmoothOfRelativeDimension 1 p := actualEtaleNodeBranch_smoothOfRelativeDimension K T r
  have hComp : f ≫ p = scalar K S := by
    change Spec.map (CommRingCat.ofHom (algebraMap B S)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq K B S).symm
  rw [← hComp]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (f ≫ p))

end WP.AlgebraicGeometry.MarkedCurves
