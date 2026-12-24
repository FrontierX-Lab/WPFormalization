import Papers.WP.Proof.Geometry.ActualGlobalPointedStableBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ThreePatchBase WP.Geometry.ProjectiveZeroMarkedPoints
namespace WP.Geometry.GlobalBoundary
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open ThreePatchBase GlobalFourMarked
variable (K L : Type) [Field K] [Field L] (σ : K →+* L)

def zeroSpecialization : Polynomial K →+* L := σ.comp (NodeAlgebra.atOrigin K).toRingHom

theorem zeroSpecialization_scalar :
    GeneralFieldFibre.scalarValue K L (zeroSpecialization K L σ) = 0 := by
  simp [GeneralFieldFibre.scalarValue, zeroSpecialization, NodeAlgebra.atOrigin]

theorem zeroSpecialization_ne_one :
    GeneralFieldFibre.scalarValue K L (zeroSpecialization K L σ) ≠ 1 := by
  rw [zeroSpecialization_scalar]
  exact zero_ne_one

def localZero : Spec (CommRingCat.of L) ⟶ Patch K :=
  GeneralMarkedFibre.openPoint K L (zeroSpecialization K L σ) (zeroSpecialization_ne_one K L σ)

@[reassoc] theorem localZero_embedding : localZero K L σ ≫
    ProjectiveMarkedSmoothing.baseEmbedding K =
      Spec.map (CommRingCat.ofHom (zeroSpecialization K L σ)) :=
  GeneralMarkedFibre.openPoint_embedding K L _ _

theorem localZero_original : localZero K L σ =
    Spec.map (CommRingCat.ofHom σ) ≫ zeroOpenBase K := by
  apply (cancel_mono (ProjectiveMarkedSmoothing.baseEmbedding K)).mp
  rw [Category.assoc, zeroOpenBase_embedding, localZero_embedding,
    ProjectiveZeroFiber.zeroPoint, ← Spec.map_comp]
  rfl

def basePoint : Fin 3 → (Spec (CommRingCat.of K) ⟶ projectiveLine K) :=
  ![affinePoint K 0, infinityPoint K, affinePoint K 1]

theorem origin_evaluation : (NodeAlgebra.atOrigin K).toRingHom =
    (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp [NodeAlgebra.atOrigin]
  · simp [NodeAlgebra.atOrigin]

theorem origin_reflection : (NodeAlgebra.atOrigin K).toRingHom.comp
    (P1AffineSymmetries.polynomialReflection K).toRingHom =
      (Polynomial.aeval (1 : K) : Polynomial K →ₐ[K] K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp [P1AffineSymmetries.polynomialReflection, NodeAlgebra.atOrigin]
  · simp [P1AffineSymmetries.polynomialReflection, NodeAlgebra.atOrigin]

@[reassoc] theorem zeroOpenBase_patch (i : Fin 3) :
    zeroOpenBase K ≫ openPatch K i = basePoint K i := by
  fin_cases i
  · change zeroOpenBase K ≫ ProjectiveMarkedSmoothing.baseEmbedding K ≫
      NonzeroProjectiveLine.linePolynomialChart K false = affinePoint K 0
    rw [← Category.assoc, zeroOpenBase_embedding]
    change Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom) ≫ _ = _
    rw [origin_evaluation]
    rfl
  · change zeroOpenBase K ≫ ProjectiveMarkedSmoothing.baseEmbedding K ≫
      NonzeroProjectiveLine.linePolynomialChart K true = infinityPoint K
    rw [← Category.assoc, zeroOpenBase_embedding]
    change Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom) ≫ _ = _
    rw [origin_evaluation]
    rfl
  · change zeroOpenBase K ≫ ProjectiveMarkedSmoothing.baseEmbedding K ≫
      lineChartEmbedding K ≫ P1AffineSymmetries.reflection K = affinePoint K 1
    rw [← Category.assoc, zeroOpenBase_embedding, P1AffineSymmetries.primary_reflection,
      ← Category.assoc, ProjectiveZeroFiber.zeroPoint, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((NodeAlgebra.atOrigin K).toRingHom.comp
      (P1AffineSymmetries.polynomialReflection K).toRingHom)) ≫ _ = _
    rw [origin_reflection]
    rfl

def boundaryPoint (i : Fin 3) : Spec (CommRingCat.of L) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom σ) ≫ basePoint K i

@[reassoc] theorem localZero_triangle (i : Fin 3) :
    localZero K L σ ≫ openPatch K i = boundaryPoint K L σ i := by
  rw [localZero_original, Category.assoc, zeroOpenBase_patch]
  rfl

/-- The common-locus coordinates are checked without any boundary specialization of units. -/
theorem common_coordinates (i : Fin 3) : SmoothParameterChanges.specialization K i X =
    ![SmoothBaseP1.parameter K, ↑(SmoothBaseP1.parameterUnit K)⁻¹,
      1 - SmoothBaseP1.parameter K] i := SmoothParameterChanges.specialization_X K i

theorem label_permutations : SmoothParameterChanges.labelPermutation =
    ![Equiv.refl (Fin 4), Equiv.swap 2 3, Equiv.swap 1 3] := rfl

abbrev Fibre (i : Fin 3) := pullback (projection K) (boundaryPoint K L σ i)
abbrev LocalFibre := pullback (ProjectiveMarkedSmoothing.structureMorphism K) (localZero K L σ)

theorem boundarySquare (i : Fin 3) : IsPullback
    (pullback.fst (ProjectiveMarkedSmoothing.structureMorphism K) (localZero K L σ) ≫
      localInclusion K i)
    (pullback.snd (ProjectiveMarkedSmoothing.structureMorphism K) (localZero K L σ))
    (projection K) (boundaryPoint K L σ i) := by
  have h := (IsPullback.of_hasPullback (ProjectiveMarkedSmoothing.structureMorphism K)
    (localZero K L σ)).paste_horiz (local_isPullback K i).flip
  rw [localZero_triangle] at h
  exact h

def toLocalIso (i : Fin 3) : Fibre K L σ i ≅ LocalFibre K L σ :=
  (boundarySquare K L σ i).isoPullback.symm

@[reassoc] theorem toLocalIso_ground (i : Fin 3) : (toLocalIso K L σ i).hom ≫
    pullback.snd _ _ = pullback.snd (projection K) (boundaryPoint K L σ i) :=
  (boundarySquare K L σ i).isoPullback_inv_snd

@[reassoc] theorem toLocalIso_inclusion (i : Fin 3) : (toLocalIso K L σ i).hom ≫
    pullback.fst _ _ ≫ localInclusion K i =
      pullback.fst (projection K) (boundaryPoint K L σ i) :=
  (boundarySquare K L σ i).isoPullback_inv_fst

def toFieldIso (i : Fin 3) : Fibre K L σ i ≅
    GeneralFieldFibre.Fibre K L (zeroSpecialization K L σ) :=
  toLocalIso K L σ i ≪≫ GeneralMarkedFibre.restrictedFibreIso K L
    (zeroSpecialization K L σ) (zeroSpecialization_ne_one K L σ)

@[reassoc] theorem toFieldIso_ground (i : Fin 3) : (toFieldIso K L σ i).hom ≫
    GeneralFieldFibre.structureMorphism K L (zeroSpecialization K L σ) =
      pullback.snd (projection K) (boundaryPoint K L σ i) := by
  rw [toFieldIso, Iso.trans_hom, Category.assoc, GeneralMarkedFibre.restrictedFibreIso_ground]
  exact toLocalIso_ground K L σ i

@[reassoc] theorem toFieldIso_total (i : Fin 3) : (toFieldIso K L σ i).hom ≫
    GeneralFieldFibre.toTotal K L (zeroSpecialization K L σ) =
      (toLocalIso K L σ i).hom ≫ pullback.fst _ _ ≫ ProjectiveMarkedSmoothing.toTotal K := by
  rw [toFieldIso, Iso.trans_hom, Category.assoc, GeneralMarkedFibre.restrictedFibreIso_total]
  rfl

def conicIso (i : Fin 3) : Fibre K L σ i ≅ ProjectiveNode.conic L :=
  toFieldIso K L σ i ≪≫ GeneralFibreGlobal.zeroFibreIso K L
    (zeroSpecialization K L σ) (zeroSpecialization_scalar K L σ)

@[reassoc] theorem conicIso_ground (i : Fin 3) : (conicIso K L σ i).hom ≫
    ProjectiveNode.structureMorphism L =
      pullback.snd (projection K) (boundaryPoint K L σ i) := by
  have h : (GeneralFibreGlobal.zeroFibreIso K L (zeroSpecialization K L σ)
      (zeroSpecialization_scalar K L σ)).hom ≫ ProjectiveNode.structureMorphism L =
        GeneralFieldFibre.structureMorphism K L (zeroSpecialization K L σ) := by
    rw [← GeneralFibreGlobal.zeroFibreIso_inv_ground K L (zeroSpecialization K L σ)
      (zeroSpecialization_scalar K L σ), Iso.hom_inv_id_assoc]
  rw [conicIso, Iso.trans_hom, Category.assoc, h, toFieldIso_ground]

@[reassoc] theorem conicIso_inv_ground (i : Fin 3) : (conicIso K L σ i).inv ≫
    pullback.snd (projection K) (boundaryPoint K L σ i) = ProjectiveNode.structureMorphism L := by
  rw [Iso.inv_comp_eq]
  exact (conicIso_ground K L σ i).symm

abbrev mark (i : Fin 3) (j : Fin 4) :=
  GlobalStability.fibreMark K L (boundaryPoint K L σ i) j

@[reassoc] theorem mark_toLocal (i : Fin 3) (j : Fin 4) :
    mark K L σ i j ≫ (toLocalIso K L σ i).hom =
      GeneralMarkedFibre.restrictedMark K L (zeroSpecialization K L σ)
        (zeroSpecialization_ne_one K L σ) (SmoothParameterChanges.labelPermutation i j) := by
  apply pullback.hom_ext
  · apply (cancel_mono (localInclusion K i)).mp
    rw [Category.assoc, Category.assoc, toLocalIso_inclusion]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ =
      GeneralMarkedFibre.restrictedMark K L _ _ _ ≫ pullback.fst _ _ ≫ _
    rw [pullback.lift_fst, GeneralMarkedFibre.restrictedMark_fst_assoc,
      ← sectionMap_original, ← Category.assoc]
    change boundaryPoint K L σ i ≫ sectionMap K j =
      (localZero K L σ ≫ openPatch K i) ≫ sectionMap K j
    rw [localZero_triangle]
  · rw [Category.assoc, toLocalIso_ground, GlobalStability.fibreMark_ground]
    exact (GeneralMarkedFibre.restrictedMark_ground K L _ _ _).symm

@[reassoc] theorem mark_conicIso (i : Fin 3) (j : Fin 4) :
    mark K L σ i j ≫ (conicIso K L σ i).hom =
      conicMark L (SmoothParameterChanges.labelPermutation i j) := by
  rw [conicIso, toFieldIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    ← Category.assoc, mark_toLocal]
  change (GeneralMarkedFibre.restrictedMark K L (zeroSpecialization K L σ)
    (zeroSpecialization_ne_one K L σ) (SmoothParameterChanges.labelPermutation i j) ≫
      (GeneralMarkedFibre.restrictedFibreIso K L (zeroSpecialization K L σ)
        (zeroSpecialization_ne_one K L σ)).hom) ≫
          (GeneralFibreGlobal.zeroFibreIso K L (zeroSpecialization K L σ)
            (zeroSpecialization_scalar K L σ)).hom = _
  rw [GeneralMarkedFibre.restrictedMark_fieldMark, GeneralMarkedFibre.fieldMark_zeroFibreIso]

end WP.Geometry.GlobalBoundary
