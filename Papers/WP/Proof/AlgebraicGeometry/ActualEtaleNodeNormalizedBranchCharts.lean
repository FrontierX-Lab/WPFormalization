import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleAbsoluteNodeNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeNormalizationResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedNodeAdjunctionBranchLine

/-! The two actual polynomial branch charts of the normalization of
an affine étale node retain the original conductor generator and the
original field algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped TensorProduct WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]

private abbrev R := CoordinateRing K
private abbrev P := Polynomial K
private abbrev Q := BranchProduct K

private local instance (priority := 2000) : Module (R K) (Q K) := Algebra.toModule

private def originalBranchProjection (right : Bool) :
    letI : Algebra (R K) (P K) :=
      (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
    Q K →ₐ[R K] P K :=
  letI : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  { (if right then AlgHom.snd K (P K) (P K) else AlgHom.fst K (P K) (P K)) with
    commutes' := fun r ↦ by cases right <;> rfl }


/-- The true affine coordinate ring of a polynomial branch pulled
back to the original affine étale node. -/
abbrev actualEtaleNodePolynomialBranchRing (right : Bool) : Type :=
  letI : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  T ⊗[R K] P K

private abbrev B := T ⊗[R K] Q K
private abbrev W (right : Bool) := actualEtaleNodePolynomialBranchRing K T right

/-- The original scalar-extended projection of the normalized affine ring. -/
def actualEtaleNodePolynomialBranchRingMap (right : Bool) : B K T →+* W K T right :=
  letI : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  (Algebra.TensorProduct.map (AlgHom.id (R K) T)
    (originalBranchProjection K right)).toRingHom

/-- The normalization branch map induced by the exact polynomial
projection on the original split-node branch product. -/
def actualEtaleNodePolynomialBranchMap (right : Bool) :
    Spec (CommRingCat.of (W K T right)) ⟶ Spec (CommRingCat.of (B K T)) :=
  Spec.map (CommRingCat.ofHom (actualEtaleNodePolynomialBranchRingMap K T right))

/-- The selected original polynomial branch immersion of the split node. -/
def actualSplitNodeSelectedPolynomialBranch (right : Bool) : Spec (CommRingCat.of (P K)) ⟶
    Spec (CommRingCat.of (Q K)) :=
  if right then rightBranchMorphism K else leftBranchMorphism K

/-- The polynomial algebra on the actual pulled-back branch is
induced by the original polynomial factor via the tensor map. -/
abbrev actualEtaleNodePolynomialBranchAlgebra (right : Bool) : Algebra (P K) (W K T right) :=
  letI : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  Algebra.TensorProduct.rightAlgebra

/-- The structure morphism to the actual original polynomial branch. -/
def actualEtaleNodePolynomialBranchProjection (right : Bool) : Spec (CommRingCat.of (W K T right)) ⟶
    Spec (CommRingCat.of (P K)) :=
  letI := actualEtaleNodePolynomialBranchAlgebra K T right
  Spec.map (CommRingCat.ofHom (algebraMap (P K) (W K T right)))

private abbrev affineScalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- The normalization projection to the original split branch product. -/
abbrev actualEtaleNodeBranchProductProjection : Spec (CommRingCat.of (B K T)) ⟶
    Spec (CommRingCat.of (Q K)) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    Q K →ₐ[R K] B K T).toRingHom)

set_option maxHeartbeats 1300000 in
-- Compute both compositions using the same branch projection on the tensor.
private theorem actualBranchProjection_commutes (right : Bool) :
    actualEtaleNodePolynomialBranchProjection K T right ≫
        actualSplitNodeSelectedPolynomialBranch K right =
      actualEtaleNodePolynomialBranchMap K T right ≫
        actualEtaleNodeBranchProductProjection K T := by
  cases right <;>
    simp only [actualEtaleNodePolynomialBranchProjection, actualEtaleNodePolynomialBranchMap,
      actualSplitNodeSelectedPolynomialBranch, Bool.false_eq_true, ↓reduceIte,
      rightBranchMorphism, leftBranchMorphism, actualEtaleNodeBranchProductProjection,
      ← Spec.map_comp] <;> rfl

/-- The genuine normalized branch preserves the chart algebra map. -/
theorem actualEtaleNodePolynomialBranchMap_comp_chartProjection (right : Bool) :
    letI : Algebra (R K) (P K) :=
      (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
    actualEtaleNodePolynomialBranchMap K T right ≫ affineScalar T (B K T) =
      affineScalar T (W K T right) := by
  let _ : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  rw [actualEtaleNodePolynomialBranchMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change actualEtaleNodePolynomialBranchRingMap K T right ((t : T) ⊗ₜ[R K] (1 : Q K)) =
    (t : T) ⊗ₜ[R K] (1 : P K)
  change (Algebra.TensorProduct.map (AlgHom.id (R K) T) (originalBranchProjection K right))
      ((t : T) ⊗ₜ[R K] (1 : Q K)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

set_option maxHeartbeats 1800000 in
-- Compute the literal outer tensor square and cancel its lower square.
/-- The polynomial branch of the genuine normalized étale chart is
the Cartesian pullback of the corresponding original split branch. -/
theorem actualEtaleNodePolynomialBranch_isPullback (right : Bool) :
    IsPullback (actualEtaleNodePolynomialBranchProjection K T right)
      (actualEtaleNodePolynomialBranchMap K T right)
      (actualSplitNodeSelectedPolynomialBranch K right)
      (actualEtaleNodeBranchProductProjection K T) := by
  let _ : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  let u := affineScalar T (B K T)
  let v := affineScalar (R K) T
  let H₁ : IsPullback (actualEtaleNodeBranchProductProjection K T) u (branchMorphism K) v :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (R K) T (Q K))).flip
  have ho : actualSplitNodeSelectedPolynomialBranch K right ≫ branchMorphism K =
      affineScalar (R K) (P K) := by
    cases right
    · exact leftBranchMorphism_comp K
    · exact rightBranchMorphism_comp K
  have hP : actualEtaleNodePolynomialBranchMap K T right ≫ u = affineScalar T (W K T right) :=
    actualEtaleNodePolynomialBranchMap_comp_chartProjection K T right
  have hOuter : IsPullback (actualEtaleNodePolynomialBranchProjection K T right)
      (actualEtaleNodePolynomialBranchMap K T right ≫ u)
      (actualSplitNodeSelectedPolynomialBranch K right ≫ branchMorphism K) v := by
    rw [hP, ho]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (R K) T (P K))).flip
  exact hOuter.of_bot (actualBranchProjection_commutes K T right) H₁

/-- Each actual normalized polynomial branch is an open subscheme of
the genuine normalized affine étale node. -/
theorem actualEtaleNodePolynomialBranch_isOpenImmersion (right : Bool) :
    IsOpenImmersion (actualEtaleNodePolynomialBranchMap K T right) := by
  have h : IsOpenImmersion (actualSplitNodeSelectedPolynomialBranch K right) := by
    cases right
    · exact leftBranch_openImmersion K
    · exact rightBranch_openImmersion K
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualEtaleNodePolynomialBranch_isPullback K T right) h

set_option maxHeartbeats 1300000 in
-- Pull back the original cover by the two actual split branches.
/-- The two genuine polynomial branch opens cover the entire actual
normalization of the affine étale node chart. -/
theorem actualEtaleNodePolynomialBranch_cover (z : Spec (CommRingCat.of (B K T))) :
    ∃ (right : Bool) (w : Spec (CommRingCat.of (W K T right))),
      actualEtaleNodePolynomialBranchMap K T right w = z := by
  let p := actualEtaleNodeBranchProductProjection K T z
  obtain h | h := branch_spectrum_cover K p
  · obtain ⟨a, ha⟩ := h
    obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback
      (actualEtaleNodePolynomialBranch_isPullback K T false) a z ha
    exact ⟨false, w, hw⟩
  · obtain ⟨a, ha⟩ := h
    obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback
      (actualEtaleNodePolynomialBranch_isPullback K T true) a z ha
    exact ⟨true, w, hw⟩

set_option maxHeartbeats 1300000 in
-- Transport the étale projection across the exact affine tensor square.
/-- The normalized branch chart retains the genuine étale
polynomial algebra induced by the original node chart. -/
theorem actualEtaleNodePolynomialBranch_etale [Algebra.Etale (R K) T] (right : Bool) :
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    Algebra.Etale (P K) (W K T right) := by
  let _ : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let hT : Etale (affineScalar (R K) T) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let H : IsPullback (actualEtaleNodePolynomialBranchProjection K T right)
      (affineScalar T (W K T right))
      (affineScalar (R K) (P K)) (affineScalar (R K) T) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (R K) T (P K))).flip
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (MorphismProperty.of_isPullback (P := @Etale) H.flip hT))

set_option maxHeartbeats 1300000 in
-- Pull the actual two-branch Cartier generator through the literal tensor map.
/-- The actual conductor ideal on each genuine branch is generated
by its own original polynomial coordinate. -/
theorem actualEtaleNodePolynomialBranch_conductor_eq_span [Module.Flat (R K) T] (right : Bool) :
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    (conductor T (0 : B K T)).map (actualEtaleNodePolynomialBranchRingMap K T right) =
      Ideal.span {algebraMap (P K) (W K T right) X} := by
  let _ : Algebra (R K) (P K) :=
    (if right then rightBranch K else leftBranch K).toRingHom.toAlgebra
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  rw [actualFlatNodeNormalization_conductor_eq_principal, Ideal.map_span, Set.image_singleton]
  congr 2
  change (Algebra.TensorProduct.map (AlgHom.id (R K) T) (originalBranchProjection K right))
      ((1 : T) ⊗ₜ[R K] (X, X)) = (1 : T) ⊗ₜ[R K] (X : P K)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  cases right <;> rfl

end WP.AlgebraicGeometry.MarkedCurves
