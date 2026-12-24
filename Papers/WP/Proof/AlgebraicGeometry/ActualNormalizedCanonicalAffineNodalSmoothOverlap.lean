import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasCommonOpenAffinePath
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasCommonOpenIntegralAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasAffineOverlapPaths
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorCast
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineFrameTensorCongr
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualConductorEvaluationPath
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineNodalSheafComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedConductorSmoothComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothAffineRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothFrameCompatibility
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalOverlapSheafCancellation
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! The actual overlap of a normalized nodal chart and the original
smooth locus is the principal open obtained by inverting its conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential TensorProduct
open Opposite TopologicalSpace
open scoped TensorProduct
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev S := actualNodalSmoothComplement q
private abbrev s := pullback.fst (v e j) (S q).ι
private abbrev d := actualNormalizedComponentConductorι q e j

set_option maxHeartbeats 1400000 in
-- Keep the actual normalization, component, and singular maps through the iterated pullback.
omit [IsAlgClosed K] [X.IsSeparated] in
/-- The actual normalized component conductor is cut out by the inverse
image of the original reduced singular locus. -/
theorem actualNormalizedComponentConductor_ker_eq_originalSingular_comap :
    (d q e j).ker = (actualNodalSingularι q).ker.comap (v e j) := by
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let a := actualNormalizationComponentι q e j
  let b := actualNodalSingularι q
  have h₁ : (d q e j).ker = (pullback.fst f b).ker.comap a :=
    actualNormalizedComponentConductor_ker_eq_comap_global q e j
  have h₂ : (pullback.fst f b).ker = b.ker.comap f :=
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion b f
  rw [h₁, h₂, ← Scheme.IdealSheafData.comap_comp,
    actualNormalizationComponentι_comp_normalization]

omit [IsAlgClosed K] [X.IsSeparated] in
/-- A point of the original normalized component lies in its genuine
smooth open exactly when it is outside the actual conductor. -/
theorem actualNormalizedComponent_smoothComplement_range :
    Set.range (s q e j) = (Set.range (d q e j))ᶜ := by
  have h := congrArg (fun I : (N e j).IdealSheafData ↦ (I.support : Set (N e j)))
    (actualNormalizedComponentConductor_ker_eq_originalSingular_comap q e j)
  rw [Scheme.Hom.support_ker, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
    Scheme.Hom.support_ker, (d q e j).isClosedEmbedding.isClosed_range.closure_eq,
    (actualNodalSingularι q).isClosedEmbedding.isClosed_range.closure_eq] at h
  rw [IsOpenImmersion.range_pullbackFst, Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange,
    Scheme.Opens.range_ι, h, ← Set.preimage_compl]
  rfl

variable [(N e j).IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y) (y : N e j)
  (C : ActualNormalizedCanonicalAffineNodalData q e j F G y)

private abbrev O := C.openSet.val
private abbrev R := Γ((O q e j F G y C).toScheme, ⊤)
private abbrev u : Spec (R q e j F G y C) ⟶ N e j :=
  let _ : IsAffine (O q e j F G y C).toScheme := C.openSet.property
  (O q e j F G y C).toScheme.isoSpec.inv ≫ (O q e j F G y C).ι

private abbrev L := Spec (CommRingCat.of (Localization.Away C.generator))
private abbrev ℓ : L q e j F G y C ⟶ Spec (R q e j F G y C) :=
  Spec.map (CommRingCat.ofHom (algebraMap (R q e j F G y C) (Localization.Away C.generator)))

set_option maxHeartbeats 1850000 in
-- Transport global sections through the genuine affine spectrum identification.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
/-- On the descended affine chart the scheme-theoretic conductor has
support exactly the zero locus of the specified local generator. -/
theorem actualNormalizedCanonicalAffineNodalData_conductorSupport :
    (u q e j F G y C) ⁻¹' Set.range (d q e j) =
      PrimeSpectrum.zeroLocus ({C.generator} : Set (R q e j F G y C)) := by
  let R₀ := R q e j F G y C
  let U := Spec R₀
  let k := u q e j F G y C
  let I := (d q e j).ker.comap k
  let V : U.affineOpens := ⟨⊤, isAffineOpen_top U⟩
  let β := (Scheme.ΓSpecIso R₀).commRingCatIsoToRingEquiv
  have hSupport : (I.support : Set U) = k ⁻¹' Set.range (d q e j) := by
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Scheme.Hom.support_ker,
      (d q e j).isClosedEmbedding.isClosed_range.closure_eq]
  have hIdeal : (I.ideal V).comap β.symm.toRingHom = Ideal.span {C.generator} :=
    (Ideal.map_comap_of_equiv β).symm.trans C.trueIdeal
  have hRing : (Scheme.ΓSpecIso R₀).inv ⁻¹' (I.ideal V : Set Γ(U, ⊤)) =
      (Ideal.span {C.generator} : Set R₀) := by
    exact congrArg (fun J : Ideal R₀ ↦ (J : Set R₀)) hIdeal
  have hTop : (I.support : Set U) = U.zeroLocus (U := ⊤) (I.ideal V) := by
    ext x
    exact Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := V)
      (show x ∈ (⊤ : U.Opens) from Set.mem_univ x)
  change k ⁻¹' Set.range (d q e j) = _
  rw [← hSupport, hTop, Spec_zeroLocus, hRing, PrimeSpectrum.zeroLocus_span]

set_option maxHeartbeats 1800000 in
-- Compare the actual geometric pullback with the spectrum of the localization.
/-- The principal localization at the conductor generator is the
actual intersection of the affine nodal open and the entire smooth open. -/
def actualNormalizedCanonicalAffineNodalData_smoothOverlap :
    L q e j F G y C ≅ pullback (u q e j F G y C) (s q e j) := by
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let p := pullback.fst k (s q e j)
  let _ : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := R q e j F G y C) C.generator
  let _ : IsOpenImmersion (s q e j) := inferInstance
  let _ : IsOpenImmersion p := inferInstance
  have h : Set.range l = Set.range p := by
    have hl : l.opensRange = PrimeSpectrum.basicOpen C.generator :=
      Scheme.Hom.opensRange_localizationAway (R := R q e j F G y C) C.generator
    rw [← Scheme.Hom.coe_opensRange, hl, show p = pullback.fst k (s q e j) from rfl,
      IsOpenImmersion.range_pullbackFst, Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange,
      actualNormalizedComponent_smoothComplement_range q e j, Set.preimage_compl,
      actualNormalizedCanonicalAffineNodalData_conductorSupport q e j F G y C,
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact IsOpenImmersion.isoOfRangeEq l p h

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
@[reassoc]
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_hom_fst :
    (actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C).hom ≫
      pullback.fst (u q e j F G y C) (s q e j) = ℓ q e j F G y C := by
  let _ : IsOpenImmersion (ℓ q e j F G y C) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := R q e j F G y C) C.generator
  unfold actualNormalizedCanonicalAffineNodalData_smoothOverlap
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

set_option maxHeartbeats 2300000 in
-- Track both projections of the actual overlap through the original frame map.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
/-- The principal overlap maps by an open immersion to the actual
original canonical-frame chart, so its ring of coefficients is étale over
the original frame ring. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_isOpenImmersion_toFrame :
    IsOpenImmersion (ℓ q e j F G y C ≫ C.toFrame) := by
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let E := actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C
  let a := (F (v e j y)).toOriginal
  let p := pullback.snd k (s q e j)
  let t := pullback.snd (v e j) (S q).ι
  have hA : C.toFrame ≫ a = k ≫ v e j := C.over_original.symm
  have h₁ : (l ≫ C.toFrame) ≫ a = (l ≫ k) ≫ v e j := by
    simp only [Category.assoc, hA]
  have hSmooth : t ≫ (S q).ι = s q e j ≫ v e j := pullback.condition.symm
  have hPull : p ≫ s q e j = pullback.fst k (s q e j) ≫ k := pullback.condition.symm
  have hLoc : E.hom ≫ pullback.fst k (s q e j) = l :=
    actualNormalizedCanonicalAffineNodalData_smoothOverlap_hom_fst q e j F G y C
  have h₂ : (E.hom ≫ p) ≫ (t ≫ (S q).ι) = (l ≫ k) ≫ v e j := by
    calc
      _ = E.hom ≫ (p ≫ s q e j) ≫ v e j := by simp only [hSmooth, Category.assoc]
      _ = (E.hom ≫ pullback.fst k (s q e j)) ≫ k ≫ v e j := by
        simp only [hPull, Category.assoc]
      _ = _ := by
        rw [hLoc]
        exact (Category.assoc l k (v e j)).symm
  let _ : IsOpenImmersion t := actualNormalizedComponent_openImmersion_overSmoothComplement q e j
  let _ : IsOpenImmersion k := inferInstance
  have hI : IsOpenImmersion ((E.hom ≫ p) ≫ (t ≫ (S q).ι)) := inferInstance
  have h₃ : IsOpenImmersion ((l ≫ C.toFrame) ≫ a) := (h₁.trans h₂.symm) ▸ hI
  exact IsOpenImmersion.of_comp (l ≫ C.toFrame) a

private abbrev A := (F (v e j y)).ring
private abbrev B := (G y).ring
/-- The coefficient ring of the actual affine overlap with the original smooth open. -/
def actualNormalizedCanonicalAffineNodalData_overlapRing := Localization.Away C.generator

private abbrev T := actualNormalizedCanonicalAffineNodalData_overlapRing q e j F G y C

private instance : CommRing (T q e j F G y C) :=
  inferInstanceAs (CommRing (Localization.Away C.generator))

private instance : Algebra (R q e j F G y C) (T q e j F G y C) :=
  inferInstanceAs (Algebra (R q e j F G y C) (Localization.Away C.generator))

private instance : IsLocalization.Away C.generator (T q e j F G y C) :=
  inferInstanceAs (IsLocalization.Away C.generator (Localization.Away C.generator))

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private abbrev overlapGround : Algebra K (T q e j F G y C) :=
  let := C.ground
  ((algebraMap (R q e j F G y C) (T q e j F G y C)).comp
    (algebraMap K (R q e j F G y C))).toAlgebra

private abbrev overlapOriginalAlgebra : Algebra (A q e j F y) (T q e j F G y C) :=
  let := actualAffineMapAlgebra C.toFrame
  ((algebraMap (R q e j F G y C) (T q e j F G y C)).comp
    (algebraMap (A q e j F y) (R q e j F G y C))).toAlgebra

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapOriginalTower :
    let := actualAffineMapAlgebra C.toFrame
    let := overlapOriginalAlgebra q e j F G y C
    IsScalarTower (A q e j F y) (R q e j F G y C) (T q e j F G y C) := by
  let := actualAffineMapAlgebra C.toFrame
  let := overlapOriginalAlgebra q e j F G y C
  exact IsScalarTower.of_algebraMap_eq (R := A q e j F y) (S := R q e j F G y C)
    (A := T q e j F G y C) fun _ ↦ rfl

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapGroundTower :
    let := C.ground
    let := overlapGround q e j F G y C
    IsScalarTower K (R q e j F G y C) (T q e j F G y C) := by
  let := C.ground
  let := overlapGround q e j F G y C
  exact IsScalarTower.of_algebraMap_eq (R := K) (S := R q e j F G y C)
    (A := T q e j F G y C) fun _ ↦ rfl

omit [IsAlgClosed K] [CharZero K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem groundTower {D E : Type} [CommRing D] [CommRing E]
    [Algebra K D] [Algebra D E] [Algebra K E]
    (h : scalar D E ≫ scalar K D = scalar K E) : IsScalarTower K D E := by
  apply IsScalarTower.of_algebraMap_eq
  rw [← Spec.map_comp] at h
  intro x
  exact (ConcreteCategory.congr_hom (Spec.map_injective h) x).symm

private theorem scalar_comp_tower (D E H : Type) [CommRing D] [CommRing E] [CommRing H]
    [Algebra D E] [Algebra E H] [Algebra D H] [IsScalarTower D E H] :
    scalar E H ≫ scalar D E = scalar D H := by
  change Spec.map (CommRingCat.ofHom (algebraMap E H)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap D E)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq D E H).symm

set_option maxHeartbeats 2000000 in
-- Use the actual open immersion produced by the comparison of the two genuine pullback projections.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapOriginalEtale :
    let := overlapOriginalAlgebra q e j F G y C
    Algebra.Etale (A q e j F y) (T q e j F G y C) := by
  let D := A q e j F y
  let E := R q e j F G y C
  let H := T q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let a := ℓ q e j F G y C ≫ C.toFrame
  let : IsOpenImmersion a :=
    actualNormalizedCanonicalAffineNodalData_smoothOverlap_isOpenImmersion_toFrame q e j F G y C
  have ha : scalar D H = a := by
    rw [← scalar_comp_tower D E H]
    have h : scalar D E = C.toFrame := actualAffineMapAlgebra_SpecMap C.toFrame
    rw [h]
    rfl
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (ha.symm ▸ (inferInstance : Etale a))

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapLocalizationEtale :
    Algebra.Etale (R q e j F G y C) (T q e j F G y C) :=
  Algebra.Etale.of_isLocalizationAway C.generator

set_option maxHeartbeats 2200000 in
-- Transport the normalized relative dimension through the actual localized nodal chart.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapSmooth (hNodal : AtWorstNodal q) :
    let := overlapGround q e j F G y C
    SmoothOfRelativeDimension 1 (scalar K (T q e j F G y C)) := by
  let E := R q e j F G y C
  let H := T q e j F G y C
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let := C.ground
  let := overlapGround q e j F G y C
  let := overlapGroundTower q e j F G y C
  let : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := E) C.generator
  let : IsOpenImmersion k := inferInstance
  let : SmoothOfRelativeDimension 1 (v e j ≫ q) := by
    rw [v, Category.assoc]
    exact actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  have h : scalar K H = l ≫ k ≫ v e j ≫ q :=
    (scalar_comp_tower K E H).symm.trans (congrArg (l ≫ ·) C.over_ground.symm)
  change SmoothOfRelativeDimension 1 (scalar K H)
  rw [h]
  let : SmoothOfRelativeDimension 1 (k ≫ v e j ≫ q) := by
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (k ≫ v e j ≫ q))
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (l ≫ k ≫ v e j ≫ q))

set_option maxHeartbeats 1600000 in
-- Read the original ground square through the literal coefficient maps.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapOriginalGroundCompatibility :
    let := (F (v e j y)).ground
    let := C.ground
    let := actualAffineMapAlgebra C.toFrame
    scalar (A q e j F y) (R q e j F G y C) ≫ scalar K (A q e j F y) =
      scalar K (R q e j F G y C) := by
  let x := v e j y
  let := (F x).ground
  let := C.ground
  let := actualAffineMapAlgebra C.toFrame
  let k := u q e j F G y C
  have hA : scalar (A q e j F y) (R q e j F G y C) = C.toFrame :=
    actualAffineMapAlgebra_SpecMap C.toFrame
  have h₁ : C.toFrame ≫ (F x).toOriginal = k ≫ v e j := C.over_original.symm
  have h₂ : (F x).toOriginal ≫ q = scalar K (A q e j F y) := (F x).projection_eq
  calc
    _ = (C.toFrame ≫ (F x).toOriginal) ≫ q := by simp only [hA, Category.assoc, h₂]
    _ = _ := by rw [h₁, Category.assoc]; exact C.over_ground

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapOriginalGroundTower :
    let := (F (v e j y)).ground
    let := C.ground
    let := overlapGround q e j F G y C
    let := actualAffineMapAlgebra C.toFrame
    let := overlapOriginalAlgebra q e j F G y C
    IsScalarTower K (A q e j F y) (T q e j F G y C) := by
  let := (F (v e j y)).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapGroundTower q e j F G y C
  let := overlapOriginalTower q e j F G y C
  have hD := overlapOriginalGroundCompatibility q e j F G y C
  apply groundTower
  rw [← scalar_comp_tower K (R q e j F G y C) (T q e j F G y C),
    ← scalar_comp_tower (A q e j F y) (R q e j F G y C) (T q e j F G y C),
    Category.assoc, hD]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 4200000 in
-- Compare the exact original fundamental maps after inverting their actual conductor.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
/-- In the coefficient ring of the genuine principal overlap, the
localization of the descended nodal comparison is the canonical smooth
comparison multiplied by the (invertible) actual conductor coefficient. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_comparison
    (hNodal : AtWorstNodal q) :
    let D := A q e j F y
    let E := R q e j F G y C
    let H := T q e j F G y C
    let := (F (v e j y)).ground
    let := C.ground
    let := overlapGround q e j F G y C
    let := actualAffineMapAlgebra C.toFrame
    let := overlapOriginalAlgebra q e j F G y C
    let := overlapGroundTower q e j F G y C
    let := overlapOriginalTower q e j F G y C
    let := overlapOriginalEtale q e j F G y C
    let := overlapLocalizationEtale q e j F G y C
    let L := (F (v e j y)).line
    let M := ActualRelativeAffineCanonicalLine.smooth (overlapSmooth q e j F G y C hNodal)
    let := overlapOriginalGroundTower q e j F G y C
    let α := (AlgebraTensorModule.cancelBaseChange D E H H L.coefficientModule).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl H H) C.comparison ≪≫ₗ
      tensorKaehlerEquivOfFormallyEtale K E H
    let β := (L.extensionCompare (T := H) M).val ≪≫ₗ TensorProduct.lid H Ω[H⁄K]
    IsUnit (algebraMap E H C.generator) ∧
      α.toLinearMap = algebraMap E H C.generator • β.toLinearMap := by
  dsimp only
  let D := A q e j F y
  let E := R q e j F G y C
  let H := T q e j F G y C
  let := (F (v e j y)).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapGroundTower q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := overlapLocalizationEtale q e j F G y C
  let L := (F (v e j y)).line
  let M := ActualRelativeAffineCanonicalLine.smooth (overlapSmooth q e j F G y C hNodal)
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let : IsScalarTower K D E := groundTower (overlapOriginalGroundCompatibility q e j F G y C)
  let := overlapOriginalGroundTower q e j F G y C
  let : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := E) C.generator
  let : IsOpenImmersion k := inferInstance
  let : IsOpenImmersion (C.toNormalizedFrame ≫ (G y).toOriginal) :=
    C.over_normalized ▸ inferInstanceAs (IsOpenImmersion k)
  let : IsOpenImmersion C.toNormalizedFrame :=
    IsOpenImmersion.of_comp C.toNormalizedFrame (G y).toOriginal
  let b : Spec (CommRingCat.of H) ⟶ Spec (B q e j G y) := l ≫ C.toNormalizedFrame
  let : IsOpenImmersion b := inferInstance
  let := actualAffineMapAlgebra b
  let := actualAffineMapAlgebra_etale b
  have hB : scalar (B q e j G y) H ≫ scalar K (B q e j G y) = scalar K H := by
    have hb : scalar (B q e j G y) H = b := actualAffineMapAlgebra_SpecMap b
    have hGround : (G y).toOriginal ≫ (v e j ≫ q) = scalar K (B q e j G y) :=
      (G y).projection_eq
    have hB' : C.toNormalizedFrame ≫ (G y).toOriginal = k := C.over_normalized.symm
    calc
      _ = l ≫ (C.toNormalizedFrame ≫ (G y).toOriginal) ≫ v e j ≫ q := by
        simp only [hb, b, ← hGround, Category.assoc]
      _ = scalar K H := by
        rw [hB', ← scalar_comp_tower K E H]
        exact congrArg (l ≫ ·) C.over_ground
  let : IsScalarTower K (B q e j G y) H := groundTower hB
  let frame : H ≃ₗ[H] Ω[H⁄K] :=
    ActualRelativeAffineCanonicalLine.extensionFrame (T := H) (G y).frame ≪≫ₗ
      ((G y).line.extensionCompare (T := H) M).val ≪≫ₗ TensorProduct.lid H Ω[H⁄K]
  exact ⟨IsLocalization.Away.algebraMap_isUnit (S := H) C.generator,
    actualNormalizedCanonicalAffineComparison_smoothRestriction K D E H L
      (overlapSmooth q e j F G y C hNodal) frame C.generator C.comparison C.comparison_D⟩


set_option maxHeartbeats 2050000 in
-- Pull the exact conductor-frame inclusion through the geometric localization and read its coefficient.
omit [X.IsSeparated] [(N e j).IsSeparated] in
/-- In the pulled frame of the literal conductor on the principal
overlap, the inclusion into the structure module has coefficient equal
to the localized generator used by the affine comparison. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorCoefficient
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let E := R q e j F G y C
    let H := T q e j F G y C
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C
      hNodal hDim).val
    unitCoefficient ((unitPullbackIso l).inv ≫
      (Scheme.Modules.pullback l).map (t.hom ≫
        (Scheme.Modules.pullback k).map (inclusion (d q e j)) ≫ (unitPullbackIso k).hom) ≫
      (unitPullbackIso l).hom) =
      (Scheme.ΓSpecIso (CommRingCat.of H)).commRingCatIsoToRingEquiv.symm
        (algebraMap E H C.generator) := by
  intro E H k l t
  have ht : unitCoefficient (t.hom ≫
      (Scheme.Modules.pullback k).map (inclusion (d q e j)) ≫ (unitPullbackIso k).hom) =
      (Scheme.ΓSpecIso E).commRingCatIsoToRingEquiv.symm C.generator :=
    (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C hNodal hDim).property
  rw [unitCoefficient_pullback, ht]
  let a := CommRingCat.ofHom (algebraMap E H)
  have hl : l = Spec.map a := rfl
  rw [hl]
  let β := (Scheme.ΓSpecIso (CommRingCat.of H)).commRingCatIsoToRingEquiv
  let α := (Scheme.ΓSpecIso E).commRingCatIsoToRingEquiv
  apply β.injective
  rw [RingEquiv.apply_symm_apply]
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality a) (α.symm C.generator)
  change β ((Spec.map a).appTop (α.symm C.generator)) =
    algebraMap E H (α (α.symm C.generator)) at hn
  change β ((Spec.map a).appTop (α.symm C.generator)) = algebraMap E H C.generator
  rw [RingEquiv.apply_symm_apply] at hn
  exact hn

private abbrev overlapConductorInclusion :
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback k).obj (ideal (d q e j))) ⟶
      unit (L q e j F G y C) :=
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  (Scheme.Modules.pullback l).map
    ((Scheme.Modules.pullback k).map (inclusion (d q e j)) ≫ (unitPullbackIso k).hom) ≫
    (unitPullbackIso l).hom

set_option maxHeartbeats 1950000 in
-- Transport the genuine conductor inclusion through the two true pullback projections.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapConductorInclusion_isIso :
    IsIso (overlapConductorInclusion q e j F G y C) := by
  let l := ℓ q e j F G y C
  let k := u q e j F G y C
  let E := actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C
  let p := pullback.snd k (s q e j)
  have hL : E.hom ≫ pullback.fst k (s q e j) = l :=
    actualNormalizedCanonicalAffineNodalData_smoothOverlap_hom_fst q e j F G y C
  have hP : p ≫ s q e j = pullback.fst k (s q e j) ≫ k := pullback.condition.symm
  have h : E.hom ≫ p ≫ s q e j = l ≫ k := by rw [hP, ← Category.assoc, hL]
  have hRange : Set.range (l ≫ k) ⊆ Set.range (s q e j) := by
    rw [← h, ← Category.assoc]
    rintro _ ⟨z, rfl⟩
    exact ⟨(E.hom ≫ p) z, rfl⟩
  have hDis := (actualNormalizedComponent_smoothComplement_disjoint_conductor q e j)
    |>.mono_left hRange
  have hIso := actualSectionIdeal_pullbackInclusion_off_range_isIso (d q e j) (l ≫ k) hDis
  let : IsIso ((Scheme.Modules.pullback l).map
      ((Scheme.Modules.pullback k).map (inclusion (d q e j)))) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp l k) _).mpr hIso
  change IsIso ((Scheme.Modules.pullback l).map
    ((Scheme.Modules.pullback k).map (inclusion (d q e j)) ≫ (unitPullbackIso k).hom) ≫
    (unitPullbackIso l).hom)
  rw [Functor.map_comp]
  infer_instance

set_option maxHeartbeats 2100000 in
-- Evaluate actual local O-linear Hom sections on the two frames for the same invertible ideal.
omit [X.IsSeparated] [(N e j).IsSeparated] in
/-- On the principal smooth overlap, evaluating a conductor Hom section
in the pulled nodal frame is evaluation along the inverse of the
genuine conductor inclusion, multiplied by the localized conductor. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorEvaluation
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (M : (L q e j F G y C).Modules) (U : (L q e j F G y C).Opens) :
    let E := R q e j F G y C
    let H := T q e j F G y C
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let I := (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback k).obj (ideal (d q e j)))
    let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C
      hNodal hDim).val
    let a := (unitPullbackIso l).inv ≫ (Scheme.Modules.pullback l).map t.hom
    let b := overlapConductorInclusion q e j F G y C
    let := overlapConductorInclusion_isIso q e j F G y C
    let c := (Scheme.ΓSpecIso (CommRingCat.of H)).commRingCatIsoToRingEquiv.symm
      (algebraMap E H C.generator)
    let cU := (L q e j F G y C).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op c
    let one : Γ(L q e j F G y C, U) := 1
    ∀ σ : HomSection (L q e j F G y C) I M U,
      WP.Geometry.ModuleHomSheaf.evaluation _ I M U σ (a.app U one) =
        cU • WP.Geometry.ModuleHomSheaf.evaluation _ I M U σ ((inv b).app U one) := by
  intro E H k l I t a b hb c cU one σ
  have hab : a ≫ b = (unitPullbackIso l).inv ≫
      (Scheme.Modules.pullback l).map (t.hom ≫ (Scheme.Modules.pullback k).map
        (inclusion (d q e j)) ≫ (unitPullbackIso k).hom) ≫ (unitPullbackIso l).hom := by
    simp only [a, b, overlapConductorInclusion, Functor.map_comp, Category.assoc]
    rfl
  have hc : unitCoefficient (a ≫ b) = c := by
    rw [hab]
    exact actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorCoefficient
      q e j F G y C hNodal hDim
  have ha : (a ≫ b) ≫ inv b = a := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have ht : a.app U one = cU • (inv b).app U one := by
    calc
      _ = (inv b).app U ((a ≫ b).app U one) :=
        congrArg (fun z : unit _ ⟶ I ↦ z.app U one) ha.symm
      _ = _ := by
        rw [unitMapValue, hc]
        change (inv b).app U (one * cU) = _
        rw [mul_comm]
        exact ((inv b).val.app (op U)).hom.map_smul cU one
  rw [ht, map_smul]


set_option maxHeartbeats 1400000 in
-- The genuine pullback Hom comparison commutes with evaluation in each actual unit frame.
private theorem pullback_unitSourceIso_hom {Y Z : Scheme.{0}} (l : Z ⟶ Y)
    {I : Y.Modules} (t : unit Y ≅ I) (M : Y.Modules) :
    let P := Scheme.Modules.pullback l
    let w := (unitPullbackIso l).symm ≪≫ P.mapIso t
    P.map (unitSourceIso Y t.symm M).hom =
      comparison l I M ≫ (unitSourceIso Z w.symm (P.obj M)).hom := by
  intro P w
  have hn := comparison_naturality l I M t.hom (𝟙 M)
  change P.map (homIso Y t.symm (Iso.refl M)).hom ≫ comparison l (unit Y) M =
    comparison l I M ≫
      mapHom Z (P.obj I) (P.obj M) (P.map t.hom) (P.map (𝟙 M)) at hn
  rw [CategoryTheory.Functor.map_id] at hn
  change P.map (homIso Y t.symm (Iso.refl M)).hom ≫ comparison l (unit Y) M =
    comparison l I M ≫ (homIso Z (P.mapIso t).symm (Iso.refl (P.obj M))).hom at hn
  conv_lhs => rw [unitSourceIso, Iso.trans_hom, Functor.map_comp,
    ← comparison_unit_evaluation l M, ← Category.assoc, hn]
  simp only [unitEvaluationIso, unitSourceIso, Iso.trans_hom, Category.assoc,
    homIso_comp_hom_assoc, Iso.refl_trans, w, Iso.trans_symm]
  rfl

private theorem unitSourceIso_hom_app {Y : Scheme.{0}} {I M : Y.Modules}
    (a : I ≅ unit Y) (U : Y.Opens) (σ : HomSection Y I M U) :
    (unitSourceIso Y a M).hom.app U σ =
      WP.Geometry.ModuleHomSheaf.evaluation Y I M U σ (a.inv.app U (1 : Γ(Y, U))) := by
  rw [unitSourceIso, Iso.trans_hom, schemeHom_comp_apply, homUnitIso_app]
  change unitSectionEquiv Y M U
    (a.inv.over U ≫ σ ≫ (SheafOfModules.overFunctor Y.ringCatSheaf U).map (𝟙 M)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

set_option maxHeartbeats 2200000 in
-- Evaluate the actual pulled Hom comparison both in the nodal frame and by the inverse inclusion.
omit [X.IsSeparated] [(N e j).IsSeparated] in
/-- The conductor Hom evaluation used in the literal nodal sheaf
isomorphism, pulled to the actual smooth overlap, differs from
evaluation by the canonical inverse conductor inclusion by the same
localized conductor coefficient as the affine canonical comparison. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_pullbackConductorHom
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (M : (N e j).Modules) (U : (L q e j F G y C).Opens) :
    let E := R q e j F G y C
    let H := T q e j F G y C
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let I := ideal (d q e j)
    let I₀ := (Scheme.Modules.pullback k).obj I
    let M₀ := (Scheme.Modules.pullback k).obj M
    let P := Scheme.Modules.pullback l
    let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C
      hNodal hDim).val
    let c := (Scheme.ΓSpecIso (CommRingCat.of H)).commRingCatIsoToRingEquiv.symm
      (algebraMap E H C.generator)
    let cU := (L q e j F G y C).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op c
    let b := overlapConductorInclusion q e j F G y C
    let := overlapConductorInclusion_isIso q e j F G y C
    let evaluateNodal := P.map (comparison k I M ≫ (unitSourceIso (Spec E) t.symm M₀).hom)
    let evaluateSmooth := P.map (comparison k I M) ≫ comparison l I₀ M₀ ≫
      (unitSourceIso (L q e j F G y C) (asIso b) (P.obj M₀)).hom
    ∀ σ : Γ(P.obj ((Scheme.Modules.pullback k).obj (homSheaf (N e j) I M)), U),
      evaluateNodal.app U σ = cU • evaluateSmooth.app U σ := by
  intro E H k l I I₀ M₀ P t c cU b hb evaluateNodal evaluateSmooth σ
  let w := (unitPullbackIso l).symm ≪≫ P.mapIso t
  let ρ := P.map (comparison k I M) ≫ comparison l I₀ M₀
  have hN : evaluateNodal = ρ ≫ (unitSourceIso _ w.symm (P.obj M₀)).hom := by
    dsimp only [evaluateNodal, ρ]
    rw [Functor.map_comp, pullback_unitSourceIso_hom l t M₀, Category.assoc]
  have hS : evaluateSmooth = ρ ≫ (unitSourceIso _ (asIso b) (P.obj M₀)).hom :=
    (Category.assoc _ _ _).symm
  rw [hN, hS, schemeHom_comp_apply ρ, schemeHom_comp_apply ρ]
  rw [unitSourceIso_hom_app w.symm, unitSourceIso_hom_app (asIso b)]
  exact actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorEvaluation
    q e j F G y C hNodal hDim (P.obj M₀) U (ρ.app U σ)

private abbrev overlapNormalizedAlgebra : Algebra (B q e j G y) (T q e j F G y C) :=
  let := actualAffineMapAlgebra C.toNormalizedFrame
  ((algebraMap (R q e j F G y C) (T q e j F G y C)).comp
    (algebraMap (B q e j G y) (R q e j F G y C))).toAlgebra

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapNormalizedTower :
    let := actualAffineMapAlgebra C.toNormalizedFrame
    let := overlapNormalizedAlgebra q e j F G y C
    IsScalarTower (B q e j G y) (R q e j F G y C) (T q e j F G y C) := by
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapNormalizedAlgebra q e j F G y C
  exact IsScalarTower.of_algebraMap_eq (R := B q e j G y) (S := R q e j F G y C)
    (A := T q e j F G y C) fun _ ↦ rfl

set_option maxHeartbeats 1300000 in
-- The original normalized chart map is the factor of an actual affine open immersion.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem normalizedChartEtale :
    let := actualAffineMapAlgebra C.toNormalizedFrame
    Algebra.Etale (B q e j G y) (R q e j F G y C) := by
  let : IsOpenImmersion (C.toNormalizedFrame ≫ (G y).toOriginal) :=
    C.over_normalized ▸ inferInstanceAs (IsOpenImmersion (u q e j F G y C))
  let : IsOpenImmersion C.toNormalizedFrame :=
    IsOpenImmersion.of_comp C.toNormalizedFrame (G y).toOriginal
  exact actualAffineMapAlgebra_etale C.toNormalizedFrame

set_option maxHeartbeats 1800000 in
-- Commute the actual normalized frame and ground maps on the specified nodal chart.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem normalizedGroundCompatibility :
    let := (G y).ground
    let := C.ground
    let := actualAffineMapAlgebra C.toNormalizedFrame
    scalar (B q e j G y) (R q e j F G y C) ≫ scalar K (B q e j G y) =
      scalar K (R q e j F G y C) := by
  let := (G y).ground
  let := C.ground
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let k := u q e j F G y C
  have hb : scalar (B q e j G y) (R q e j F G y C) = C.toNormalizedFrame :=
    actualAffineMapAlgebra_SpecMap C.toNormalizedFrame
  have h₁ : C.toNormalizedFrame ≫ (G y).toOriginal = k := C.over_normalized.symm
  have h₂ : (G y).toOriginal ≫ (v e j ≫ q) = scalar K (B q e j G y) :=
    (G y).projection_eq
  calc
    _ = (C.toNormalizedFrame ≫ (G y).toOriginal) ≫ v e j ≫ q := by
      simp only [hb, ← h₂, Category.assoc]
    _ = _ := by rw [h₁]; exact C.over_ground

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem normalizedGroundTower :
    let := (G y).ground
    let := C.ground
    let := actualAffineMapAlgebra C.toNormalizedFrame
    IsScalarTower K (B q e j G y) (R q e j F G y C) := by
  let := (G y).ground
  let := C.ground
  let := actualAffineMapAlgebra C.toNormalizedFrame
  exact groundTower (normalizedGroundCompatibility q e j F G y C)

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapNormalizedGroundTower :
    let := (G y).ground
    let := C.ground
    let := overlapGround q e j F G y C
    let := actualAffineMapAlgebra C.toNormalizedFrame
    let := overlapNormalizedAlgebra q e j F G y C
    IsScalarTower K (B q e j G y) (T q e j F G y C) := by
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapGroundTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  apply groundTower
  rw [← scalar_comp_tower K (R q e j F G y C) (T q e j F G y C),
    ← scalar_comp_tower (B q e j G y) (R q e j F G y C) (T q e j F G y C),
    Category.assoc, normalizedGroundCompatibility q e j F G y C]

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapNormalizedEtale :
    let := overlapNormalizedAlgebra q e j F G y C
    Algebra.Etale (B q e j G y) (T q e j F G y C) := by
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let := normalizedChartEtale q e j F G y C
  let := overlapLocalizationEtale q e j F G y C
  exact Algebra.Etale.comp (B q e j G y) (R q e j F G y C) (T q e j F G y C)

set_option maxHeartbeats 1800000 in
-- Read smoothness of the original affine nodal neighborhood within the normalized component.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem nodalChartSmooth (hNodal : AtWorstNodal q) :
    let := C.ground
    SmoothOfRelativeDimension 1 (scalar K (R q e j F G y C)) := by
  let := C.ground
  let k := u q e j F G y C
  let : IsOpenImmersion k := inferInstance
  let : SmoothOfRelativeDimension 1 (v e j ≫ q) := by
    rw [v, Category.assoc]
    exact actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  change SmoothOfRelativeDimension 1 (scalar K (R q e j F G y C))
  have h : k ≫ v e j ≫ q = scalar K (R q e j F G y C) := C.over_ground
  rw [← h]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (k ≫ v e j ≫ q))

set_option maxRecDepth 2500 in
set_option maxHeartbeats 4300000 in
-- Return to the exact original normalized chart module before passing to associated sheaves.
omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
/-- On the actual principal overlap the two original affine canonical
frame modules compare by the localized nodal map with exactly the
invertible conductor coefficient. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_normalizedFrame
    (hNodal : AtWorstNodal q) :
    let D := A q e j F y
    let J := B q e j G y
    let E := R q e j F G y C
    let H := T q e j F G y C
    let := (F (v e j y)).ground
    let := (G y).ground
    let := C.ground
    let := overlapGround q e j F G y C
    let := actualAffineMapAlgebra C.toFrame
    let := actualAffineMapAlgebra C.toNormalizedFrame
    let := overlapOriginalAlgebra q e j F G y C
    let := overlapNormalizedAlgebra q e j F G y C
    let := overlapGroundTower q e j F G y C
    let := overlapOriginalTower q e j F G y C
    let := overlapNormalizedTower q e j F G y C
    let := overlapOriginalGroundTower q e j F G y C
    let := normalizedGroundTower q e j F G y C
    let := overlapNormalizedGroundTower q e j F G y C
    let := overlapOriginalEtale q e j F G y C
    let := normalizedChartEtale q e j F G y C
    let := overlapNormalizedEtale q e j F G y C
    let L := (F (v e j y)).line
    let M := (G y).line
    let N₀ := ActualRelativeAffineCanonicalLine.smooth (nodalChartSmooth q e j F G y C hNodal)
    let e := (M.extensionCompare (T := E) N₀).val ≪≫ₗ TensorProduct.lid E Ω[E⁄K]
    let α := (AlgebraTensorModule.cancelBaseChange D E H H L.coefficientModule).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl H H) (C.comparison ≪≫ₗ e.symm) ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange J E H H M.coefficientModule
    α.toLinearMap =
      algebraMap E H C.generator • (L.extensionCompare (T := H) M).val.toLinearMap := by
  let D := A q e j F y
  let J := B q e j G y
  let E := R q e j F G y C
  let H := T q e j F G y C
  let := (F (v e j y)).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapGroundTower q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let := overlapOriginalGroundTower q e j F G y C
  let := normalizedGroundTower q e j F G y C
  let := overlapNormalizedGroundTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := normalizedChartEtale q e j F G y C
  let := overlapNormalizedEtale q e j F G y C
  let := overlapLocalizationEtale q e j F G y C
  let L := (F (v e j y)).line
  let M := (G y).line
  let hR := nodalChartSmooth q e j F G y C hNodal
  let hS := overlapSmooth q e j F G y C hNodal
  let Z := ActualRelativeAffineCanonicalLine.smooth hS
  let frame : H ≃ₗ[H] Ω[H⁄K] :=
    ActualRelativeAffineCanonicalLine.extensionFrame (T := H) (G y).frame ≪≫ₗ
      (M.extensionCompare (T := H) Z).val ≪≫ₗ TensorProduct.lid H Ω[H⁄K]
  exact actualNormalizedCanonicalAffineComparison_smoothRestriction_normalizedFrame
    (A := D) (B := J) (R := E) (S := H) L M hR hS frame C.generator C.comparison C.comparison_D

private abbrev originalCanonicalPullback :=
  (Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)
private abbrev normalizedCanonicalPullback :=
  (Scheme.Modules.pullback (u q e j F G y C)).obj (actualCanonicalModuleAtlasLine G)
private abbrev normalizedTwistPullback :=
  (Scheme.Modules.pullback (u q e j F G y C)).obj
    (actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G))

set_option maxHeartbeats 1700000 in
-- Read the literal original canonical atlas in its actual étale affine frame.
private def originalNodalFrameReadout :
    let := (F (v e j y)).ground
    let := actualAffineMapAlgebra C.toFrame
    let E := R q e j F G y C
    (Scheme.Modules.pullback (u q e j F G y C)).obj (originalCanonicalPullback q e j F) ≅
      tilde (ModuleCat.of E (E ⊗[A q e j F y] (F (v e j y)).line.coefficientModule)) := by
  let x := v e j y
  let := (F x).ground
  let := actualAffineMapAlgebra C.toFrame
  let D := A q e j F y
  let E := R q e j F G y C
  let a := (F x).toOriginal
  let k := u q e j F G y C
  let α := algebraMap D E
  let M := actualCanonicalModuleAtlasLine F
  have ha : Spec.map (CommRingCat.ofHom α) ≫ a = k ≫ v e j :=
    (congrArg (· ≫ a) (Spec.map_preimage C.toFrame)).trans C.over_original.symm
  let e₀ := WP.AlgebraicGeometry.affineCoefficientExtension_obj
    (S := E) (F x).line.coefficientModule
  exact (Scheme.Modules.pullbackComp k (v e j)).app M ≪≫
    (Scheme.Modules.pullbackCongr ha.symm).app M ≪≫
    actualCanonicalModuleAtlasLine_affineFrameScalarIso F x α ≪≫
    (tilde.functor E).mapIso (eqToIso e₀)

set_option maxHeartbeats 1700000 in
-- Read the literal normalized canonical atlas in its actual affine frame on the same chart.
private def normalizedNodalFrameReadout :
    let := (G y).ground
    let := actualAffineMapAlgebra C.toNormalizedFrame
    let E := R q e j F G y C
    normalizedCanonicalPullback q e j F G y C ≅
      tilde (ModuleCat.of E (E ⊗[B q e j G y] (G y).line.coefficientModule)) := by
  let := (G y).ground
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let J := B q e j G y
  let E := R q e j F G y C
  let b := (G y).toOriginal
  let k := u q e j F G y C
  let ζ := algebraMap J E
  let M := actualCanonicalModuleAtlasLine G
  have hb : Spec.map (CommRingCat.ofHom ζ) ≫ b = k :=
    (congrArg (· ≫ b) (Spec.map_preimage C.toNormalizedFrame)).trans C.over_normalized.symm
  let e₀ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj
    (S := E) (G y).line.coefficientModule)
  exact (Scheme.Modules.pullbackCongr hb.symm).app M ≪≫
    actualCanonicalModuleAtlasLine_affineFrameScalarIso G y ζ ≪≫
    (tilde.functor E).mapIso e₀

set_option maxHeartbeats 1500000 in
-- The nodal numerator uses exactly the smooth differential readout from the normalized frame.
private def nodalFrameMap (hNodal : AtWorstNodal q) :
    let E := R q e j F G y C
    let := (F (v e j y)).ground
    let := (G y).ground
    let := C.ground
    let := actualAffineMapAlgebra C.toFrame
    let := actualAffineMapAlgebra C.toNormalizedFrame
    E ⊗[A q e j F y] (F (v e j y)).line.coefficientModule ≃ₗ[E]
      E ⊗[B q e j G y] (G y).line.coefficientModule := by
  let E := R q e j F G y C
  let := (F (v e j y)).ground
  let := (G y).ground
  let := C.ground
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := normalizedGroundTower q e j F G y C
  let := normalizedChartEtale q e j F G y C
  let N₀ := ActualRelativeAffineCanonicalLine.smooth (nodalChartSmooth q e j F G y C hNodal)
  exact C.comparison ≪≫ₗ (((G y).line.extensionCompare (T := E) N₀).val ≪≫ₗ
    TensorProduct.lid E Ω[E⁄K]).symm

private def nodalConductorEvaluationIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    normalizedTwistPullback q e j F G y C ≅ normalizedCanonicalPullback q e j F G y C := by
  let k := u q e j F G y C
  let I := ideal (d q e j)
  let M := actualCanonicalModuleAtlasLine G
  let M₀ := (Scheme.Modules.pullback k).obj M
  let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C hNodal hDim).val
  let : IsIso (comparison k I M) :=
    actualNormalizedComponentConductorTwist_homComparison_isIso q e j hNodal hDim k M
  exact asIso (comparison k I M) ≪≫ unitSourceIso (Spec (R q e j F G y C)) t.symm M₀

private theorem linearEquiv_toModuleIso_trans {D V W Z : Type} [CommRing D]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] [AddCommGroup Z] [Module D Z]
    (a : V ≃ₗ[D] W) (b : W ≃ₗ[D] Z) :
    (a ≪≫ₗ b).toModuleIso = a.toModuleIso ≪≫ b.toModuleIso := rfl

private theorem linearEquiv_toModuleIso_symm {D V W : Type} [CommRing D]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] (a : V ≃ₗ[D] W) :
    a.symm.toModuleIso = a.toModuleIso.symm := rfl

set_option maxRecDepth 2700 in
set_option maxHeartbeats 3200000 in
-- Expand the original sheaf isomorphism and combine its linear maps through the genuine affine readouts.
private theorem nodalSheafIso_factorization
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim =
      originalNodalFrameReadout q e j F G y C ≪≫
        (tilde.functor (R q e j F G y C)).mapIso (nodalFrameMap q e j F G y C hNodal).toModuleIso ≪≫
        (normalizedNodalFrameReadout q e j F G y C).symm ≪≫
        (nodalConductorEvaluationIso q e j F G y C hNodal hDim).symm := by
  unfold actualNormalizedCanonicalAffineNodalData_sheafIso
  simp only [originalNodalFrameReadout, normalizedNodalFrameReadout, nodalFrameMap,
    nodalConductorEvaluationIso, unitSourceIso, linearEquiv_toModuleIso_trans,
    linearEquiv_toModuleIso_symm, Iso.trans_symm,
    Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]
  rfl

set_option maxHeartbeats 2200000 in
-- Factor the genuine conductor Hom comparison through the unit off the actual conductor.
private def smoothOverlapConductorEvaluationIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let P := Scheme.Modules.pullback (ℓ q e j F G y C)
    P.obj (normalizedTwistPullback q e j F G y C) ≅
      P.obj (normalizedCanonicalPullback q e j F G y C) := by
  let E := R q e j F G y C
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let Kp := Scheme.Modules.pullback k
  let P := Scheme.Modules.pullback l
  let I := ideal (d q e j)
  let M := actualCanonicalModuleAtlasLine G
  let I₀ := Kp.obj I
  let M₀ := Kp.obj M
  let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C hNodal hDim).val
  let b := overlapConductorInclusion q e j F G y C
  let : IsIso b := overlapConductorInclusion_isIso q e j F G y C
  let : IsIso (comparison k I M) :=
    actualNormalizedComponentConductorTwist_homComparison_isIso q e j hNodal hDim k M
  let u₀ := (homIso (Spec E) t.symm (Iso.refl M₀))
  let u₁ := homIso (L q e j F G y C) (P.mapIso t).symm (Iso.refl (P.obj M₀))
  let : IsIso (comparison l (unit (Spec E)) M₀) := comparison_unit_isIso l M₀
  have h := comparison_naturality l I₀ M₀ t.hom (𝟙 M₀)
  rw [CategoryTheory.Functor.map_id] at h
  have h' : P.map u₀.hom ≫ comparison l (unit (Spec E)) M₀ =
      comparison l I₀ M₀ ≫ u₁.hom := h
  let : IsIso (comparison l I₀ M₀ ≫ u₁.hom) := h' ▸ inferInstance
  let : IsIso (comparison l I₀ M₀) := IsIso.of_isIso_comp_right _ u₁.hom
  exact P.mapIso (asIso (comparison k I M)) ≪≫ asIso (comparison l I₀ M₀) ≪≫
    unitSourceIso (L q e j F G y C) (asIso b) (P.obj M₀)

private def localizedAffineFrameReadout {D E H : Type} [CommRing D] [CommRing E] [CommRing H]
    [Algebra D E] [Algebra D H] [Algebra E H] [IsScalarTower D E H] (M : ModuleCat D) :
    let k := CommRingCat.ofHom (algebraMap E H)
    (Scheme.Modules.pullback (Spec.map k)).obj (tilde (ModuleCat.of E (E ⊗[D] M))) ≅
      tilde (ModuleCat.of H (H ⊗[D] M)) :=
  let k := CommRingCat.ofHom (algebraMap E H)
  affineTensorPullback k rfl (ModuleCat.of E (E ⊗[D] M)) ≪≫
    (tilde.functor (CommRingCat.of H)).mapIso
      (AlgebraTensorModule.cancelBaseChange D E H H M).toModuleIso

set_option maxRecDepth 2800 in
set_option maxHeartbeats 3500000 in
-- Compare the two original affine frames after the actual principal localization.
/-- The canonical smooth affine comparison on the actual common
principal open, followed by the intrinsic inverse conductor evaluation. -/
def actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let l := ℓ q e j F G y C
    let k := u q e j F G y C
    (Scheme.Modules.pullback l).obj
        ((Scheme.Modules.pullback k).obj (originalCanonicalPullback q e j F)) ≅
      (Scheme.Modules.pullback l).obj (normalizedTwistPullback q e j F G y C) := by
  let D := A q e j F y
  let J := B q e j G y
  let E := R q e j F G y C
  let H := T q e j F G y C
  let := (F (v e j y)).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let := overlapOriginalGroundTower q e j F G y C
  let := overlapNormalizedGroundTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := overlapNormalizedEtale q e j F G y C
  let L := (F (v e j y)).line
  let M := (G y).line
  let P := Scheme.Modules.pullback (ℓ q e j F G y C)
  let source := P.mapIso (originalNodalFrameReadout q e j F G y C) ≪≫
    localizedAffineFrameReadout (D := D) (E := E) (H := H) L.coefficientModule
  let target := P.mapIso (normalizedNodalFrameReadout q e j F G y C) ≪≫
    localizedAffineFrameReadout (D := J) (E := E) (H := H) M.coefficientModule
  let β := (L.extensionCompare (T := H) M).val.toModuleIso
  exact source ≪≫ (tilde.functor (CommRingCat.of H)).mapIso β ≪≫ target.symm ≪≫
    (smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim).symm

set_option maxRecDepth 3200 in
set_option maxHeartbeats 6500000 in
-- The genuine affine pullback and the two conductor evaluations have the same invertible scalar.
/-- The explicit descended nodal sheaf isomorphism restricts to the
canonical smooth comparison on the same actual principal open of the
original normalized component. -/
theorem actualNormalizedCanonicalAffineNodalData_sheafIso_smoothOverlap
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    (Scheme.Modules.pullback (ℓ q e j F G y C)).mapIso
        (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim) =
      actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso
        q e j F G y C hNodal hDim := by
  let D := A q e j F y
  let J := B q e j G y
  let E := R q e j F G y C
  let H := T q e j F G y C
  let := (F (v e j y)).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let := overlapOriginalGroundTower q e j F G y C
  let := overlapNormalizedGroundTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := overlapNormalizedEtale q e j F G y C
  let L := (F (v e j y)).line
  let M := (G y).line
  let P := Scheme.Modules.pullback (ℓ q e j F G y C)
  let p := originalNodalFrameReadout q e j F G y C
  let t := normalizedNodalFrameReadout q e j F G y C
  let p' := localizedAffineFrameReadout (D := D) (E := E) (H := H) L.coefficientModule
  let t' := localizedAffineFrameReadout (D := J) (E := E) (H := H) M.coefficientModule
  let source := P.mapIso p ≪≫ p'
  let target := P.mapIso t ≪≫ t'
  let β := (L.extensionCompare (T := H) M).val.toModuleIso
  let m := nodalFrameMap q e j F G y C hNodal
  let c := algebraMap E H C.generator
  have hc : IsUnit c := IsLocalization.Away.algebraMap_isUnit (S := H) C.generator
  let z := hc.unit
  have hz : (z : H) = c := hc.unit_spec
  let a := P.mapIso (nodalConductorEvaluationIso q e j F G y C hNodal hDim)
  let b := smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim
  let f := P.mapIso (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim)
  let g := actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso
    q e j F G y C hNodal hDim
  let W := tilde.functor (CommRingCat.of H)
  let W₀ := tilde.functor E
  let jMap := W₀.map m.toModuleIso.hom
  have hh := actualNormalizedCanonicalAffineNodalData_smoothOverlap_normalizedFrame
    q e j F G y C hNodal
  have he : ((AlgebraTensorModule.cancelBaseChange D E H H L.coefficientModule).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl H H) m ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange J E H H M.coefficientModule).toLinearMap =
      (z : H) • β.hom.hom := by
    rw [hz]
    exact hh
  have hMap : P.map jMap ≫ t'.hom = p'.hom ≫ W.map (ModuleCat.ofHom ((z : H) • β.hom.hom)) :=
    actualAffineTensorPullback_frame_hom m ((z : H) • β.hom.hom) he
  have hF : f.hom ≫ a.hom ≫ target.hom = source.hom ≫
      tilde.map (ModuleCat.ofHom ((z : H) • β.hom.hom)) := by
    have hf' : f = P.mapIso p ≪≫ P.mapIso (W₀.mapIso m.toModuleIso) ≪≫
        (P.mapIso t).symm ≪≫ a.symm := by
      dsimp only [f, a]
      rw [nodalSheafIso_factorization]
      simp only [p, t, m, W₀, Functor.mapIso_trans, Functor.mapIso_symm]
      rfl
    rw [hf']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      target, source, Functor.mapIso_hom]
    rw [show P.map t.hom = (P.mapIso t).hom from rfl, Iso.inv_hom_id_assoc]
    exact congrArg (P.map p.hom ≫ ·) hMap
  have hG : g.hom ≫ b.hom ≫ target.hom = source.hom ≫ tilde.map β.hom := by
    have hg : g = source ≪≫ W.mapIso β ≪≫ target.symm ≪≫ b.symm := rfl
    rw [hg]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom]
    rfl
  let TP : (Spec (CommRingCat.of H)).Modules := P.obj (normalizedTwistPullback q e j F G y C)
  let MP : (Spec (CommRingCat.of H)).Modules := P.obj (normalizedCanonicalPullback q e j F G y C)
  let aHom : TP ⟶ MP := a.hom
  let bHom : TP ⟶ MP := b.hom
  let : IsIso bHom := inferInstanceAs (IsIso b.hom)
  let r := (Spec (CommRingCat.of H)).presheaf.map
    (homOfLE (show (⊤ : (Spec (CommRingCat.of H)).Opens) ≤ ⊤ from le_rfl)).op
    ((Scheme.ΓSpecIso (CommRingCat.of H)).inv (z : H))
  have hEval (x : Γ(TP, ⊤)) : aHom.app ⊤ x = r • bHom.app ⊤ x := by
    dsimp only [r]
    rw [hz]
    have h := actualNormalizedCanonicalAffineNodalData_smoothOverlap_pullbackConductorHom
      q e j F G y C hNodal hDim (actualCanonicalModuleAtlasLine G) ⊤ x
    exact h
  apply Iso.ext
  exact actualAffineAssociatedMaps_eq_of_commonUnitFactor source target f.hom g.hom
    aHom bHom z β.hom hF hG hEval

private abbrev overlapToNormalizedSmooth :
    L q e j F G y C ⟶ pullback (v e j) (S q).ι :=
  (actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C).hom ≫
    pullback.snd (u q e j F G y C) (s q e j)

omit [IsAlgClosed K] [X.IsSeparated] [(N e j).IsSeparated] in
private theorem overlapSmooth_path :
    overlapToNormalizedSmooth q e j F G y C ≫ s q e j =
      ℓ q e j F G y C ≫ u q e j F G y C := by
  let E := actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C
  let k := u q e j F G y C
  change (E.hom ≫ pullback.snd k (s q e j)) ≫ s q e j = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    actualNormalizedCanonicalAffineNodalData_smoothOverlap_hom_fst]

set_option maxRecDepth 2700 in
set_option maxHeartbeats 5000000 in
-- The genuine conductor inclusion is pulled through both sides of the actual intersection square.
/-- The local smooth conductor evaluation used by the nodal overlap
comparison is the actual restriction of the conductor evaluation on
the whole normalized smooth complement, transported through the
literal pullback square. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorPath
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let w := overlapToNormalizedSmooth q e j F G y C
    let j₀ := s q e j
    let P := Scheme.Modules.pullback w
    let I := ideal (d q e j)
    let M := actualCanonicalModuleAtlasLine G
    let H := homSheaf (N e j) I M
    let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
    let b := actualClosedIdeal_pullbackUnit_of_disjoint (d q e j) j₀
      (actualNormalizedComponent_smoothComplement_disjoint_conductor q e j)
    let m := comparison j₀ I M ≫ (unitSourceIso _ b ((Scheme.Modules.pullback j₀).obj M)).hom
    E.hom.app H ≫ (smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim).hom =
      P.map m ≫ E.hom.app M := by
  intro k l w j₀ P I M H E b m
  let a := inclusion (d q e j)
  let eL := Scheme.Modules.pullbackComp l k
  let eR := Scheme.Modules.pullbackComp w j₀
  let c := Scheme.Modules.pullbackCongr (overlapSmooth_path q e j F G y C)
  let bL := overlapConductorInclusion q e j F G y C
  let : IsIso bL := overlapConductorInclusion_isIso q e j F G y C
  have hDis := actualNormalizedComponent_smoothComplement_disjoint_conductor q e j
  have hR : Set.range (w ≫ j₀) ⊆ Set.range j₀ := by
    rintro _ ⟨z, rfl⟩
    exact ⟨w z, rfl⟩
  let : IsIso ((Scheme.Modules.pullback j₀).map a) :=
    actualSectionIdeal_pullbackInclusion_off_range_isIso (d q e j) j₀ hDis
  let : IsIso ((Scheme.Modules.pullback (w ≫ j₀)).map a) :=
    actualSectionIdeal_pullbackInclusion_off_range_isIso (d q e j) (w ≫ j₀)
      (hDis.mono_left hR)
  let : IsIso ((Scheme.Modules.pullback (l ≫ k)).map a) := by
    rw [← overlapSmooth_path q e j F G y C]
    infer_instance
  let eLC := actualUnitInclusionEvaluation (l ≫ k) a M
  let eRC := actualUnitInclusionEvaluation (w ≫ j₀) a M
  let eL₀ := smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim
  have hbL : asIso bL = eL.app I ≪≫
      asIso ((Scheme.Modules.pullback (l ≫ k)).map a) ≪≫ unitPullbackIso (l ≫ k) := by
    apply Iso.ext
    exact actualIteratedUnitInclusion_comp l k a
  have hv : eL₀.hom ≫ eL.hom.app M = eL.hom.app H ≫ eLC := by
    dsimp only [eL₀, smoothOverlapConductorEvaluationIso, eLC, actualUnitInclusionEvaluation]
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    rw [← Iso.trans_assoc] at hbL
    rw [show asIso (overlapConductorInclusion q e j F G y C) = asIso bL from rfl, hbL]
    exact actualUnitInclusionEvaluation_comp l k a
  have hbR : b = asIso ((Scheme.Modules.pullback j₀).map a) ≪≫ unitPullbackIso j₀ := by
    apply Iso.ext
    exact actualClosedIdeal_pullbackUnit_of_disjoint_hom (d q e j) j₀ hDis
  have hm : m = actualUnitInclusionEvaluation j₀ a M := by
    dsimp only [m, actualUnitInclusionEvaluation]
    rw [hbR]
  have hw : P.map m ≫ eR.hom.app M = eR.hom.app H ≫ eRC := by
    rw [hm]
    exact actualUnitInclusionEvaluation_map w j₀ a
  have hc : c.hom.app H ≫ eLC = eRC ≫ c.hom.app M :=
    actualUnitInclusionEvaluation_congr (overlapSmooth_path q e j F G y C) a M
  apply (cancel_mono (eL.hom.app M)).mp
  change (eR.hom.app H ≫ c.hom.app H ≫ eL.inv.app H) ≫ eL₀.hom ≫ eL.hom.app M =
    (P.map m ≫ eR.hom.app M ≫ c.hom.app M ≫ eL.inv.app M) ≫ eL.hom.app M
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hv, Iso.inv_hom_id_app_assoc, hc, ← Category.assoc (P.map m) (eR.hom.app M), hw]
  simp only [Category.assoc]
  exact congrArg (fun z ↦ eR.hom.app H ≫ eRC ≫ z) (Category.comp_id (c.hom.app M)).symm

set_option maxRecDepth 2900 in
set_option maxHeartbeats 3500000 in
-- Read the existing whole smooth comparison on the actual principal affine chart.
/-- On the original principal conductor complement, the whole smooth
canonical comparison reads as the original coefficient comparison in
the two direct affine tensor frames. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_numeratorReadout :
    let j₀ := s q e j
    let w := overlapToNormalizedSmooth q e j F G y C
    let MF := actualCanonicalModuleAtlasLine F
    let MG := actualCanonicalModuleAtlasLine G
    let H := T q e j F G y C
    let D := A q e j F y
    let B₀ := B q e j G y
    let := (F (v e j y)).ground
    let := (G y).ground
    let := overlapGround q e j F G y C
    let := overlapOriginalAlgebra q e j F G y C
    let := overlapNormalizedAlgebra q e j F G y C
    let := overlapOriginalGroundTower q e j F G y C
    let := overlapNormalizedGroundTower q e j F G y C
    let := overlapOriginalEtale q e j F G y C
    let := overlapNormalizedEtale q e j F G y C
    let a := CommRingCat.ofHom (algebraMap D H)
    let b := CommRingCat.ofHom (algebraMap B₀ H)
    ∃ (ha : w ≫ j₀ ≫ v e j = Spec.map a ≫ (F (v e j y)).toOriginal)
      (hb : w ≫ j₀ = Spec.map b ≫ (G y).toOriginal),
    let J₁ := (Scheme.Modules.pullbackCongr ha).app MF ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso F (v e j y) (T := H) a rfl
    let J₂ := (Scheme.Modules.pullbackCongr hb).app MG ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) b rfl
    let Fw := Scheme.Modules.pullback w
    let E := ((Scheme.Modules.pullbackComp w (j₀ ≫ v e j)).app MF).symm ≪≫
      Fw.mapIso ((Scheme.Modules.pullbackComp j₀ (v e j)).app MF).symm ≪≫
      Fw.mapIso (actualNormalizedCanonical_compareOnOriginalSmoothComplement e j F G) ≪≫
      (Scheme.Modules.pullbackComp w j₀).app MG
    J₁.inv ≫ E.hom ≫ J₂.hom =
      (tilde.functor (CommRingCat.of H)).map
        (((F (v e j y)).line.extensionCompare (T := H) (G y).line).val.toModuleIso.hom) := by
  let S₀ := S q
  let f := v e j
  let j₀ := s q e j
  let w := overlapToNormalizedSmooth q e j F G y C
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let H := T q e j F G y C
  let D := A q e j F y
  let B₀ := B q e j G y
  let E₀ := R q e j F G y C
  let := (F (f y)).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapOriginalGroundTower q e j F G y C
  let := overlapNormalizedGroundTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := overlapNormalizedEtale q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let a := CommRingCat.ofHom (algebraMap D H)
  let b := CommRingCat.ofHom (algebraMap B₀ H)
  let U := (O q e j F G y C).toScheme
  let : IsAffine U := C.openSet.property
  let : Nonempty U := ⟨⟨y, C.point_mem⟩⟩
  let : IsIntegral U := isIntegral_of_isOpenImmersion (O q e j F G y C).ι
  let : IsDomain E₀ := inferInstance
  let : Nonempty (Spec E₀) := ⟨U.isoSpec.hom ⟨y, C.point_mem⟩⟩
  let : IsIntegral (Spec E₀) := isIntegral_of_isOpenImmersion U.isoSpec.inv
  let : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := E₀) C.generator
  have hNZ : C.generator ≠ 0 := isRegular_iff_ne_zero'.mp C.regular
  have ha₀ : l.opensRange = PrimeSpectrum.basicOpen C.generator :=
    Scheme.Hom.opensRange_localizationAway (R := E₀) C.generator
  have hne : l.opensRange ≠ ⊥ := fun hb ↦
    hNZ ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp (ha₀.symm.trans hb)).eq_zero
  have hd : ((l.opensRange : (Spec E₀).Opens) : Set (Spec E₀)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h ↦ hne (SetLike.coe_injective h))
  obtain ⟨_, z, _⟩ := hd
  let : Nonempty (Spec (CommRingCat.of H)) := ⟨z⟩
  let : IsIntegral (Spec (CommRingCat.of H)) := isIntegral_of_isOpenImmersion l
  let : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion
    ((actualNormalizedCanonicalAffineNodalData_smoothOverlap q e j F G y C).hom ≫
      pullback.snd k j₀))
  let w₀ := pullback.snd f S₀.ι
  let : IsOpenImmersion w₀ := actualNormalizedComponent_openImmersion_overSmoothComplement q e j
  have hj : j₀ ≫ f = w₀ ≫ S₀.ι := pullback.condition (f := f) (g := S₀.ι)
  let : IsOpenImmersion (j₀ ≫ f) := hj.symm ▸ inferInstanceAs (IsOpenImmersion (w₀ ≫ S₀.ι))
  let : (pullback f S₀.ι).IsSeparated := ⟨by rw [← terminal.comp_from j₀]; infer_instance⟩
  have hR := actualCommonOpen_pullback_preimage_range f S₀.ι
  have hl : l = scalar E₀ H := rfl
  have ha : Spec.map a = l ≫ C.toFrame := by
    calc
      _ = scalar D H := rfl
      _ = scalar E₀ H ≫ scalar D E₀ := (scalar_comp_tower D E₀ H).symm
      _ = _ := congrArg₂ (fun g : L q e j F G y C ⟶ Spec E₀ => fun t : Spec E₀ ⟶ Spec D => g ≫ t)
        hl.symm (actualAffineMapAlgebra_SpecMap C.toFrame)
  have hb : Spec.map b = l ≫ C.toNormalizedFrame := by
    calc
      _ = scalar B₀ H := rfl
      _ = scalar E₀ H ≫ scalar B₀ E₀ := (scalar_comp_tower B₀ E₀ H).symm
      _ = _ := congrArg₂ (fun g : L q e j F G y C ⟶ Spec E₀ => fun t : Spec E₀ ⟶ Spec B₀ => g ≫ t)
        hl.symm (actualAffineMapAlgebra_SpecMap C.toNormalizedFrame)
  have hA : w ≫ j₀ ≫ f = Spec.map a ≫ (F (f y)).toOriginal := by
    calc
      _ = (w ≫ j₀) ≫ f := (Category.assoc _ _ _).symm
      _ = (l ≫ k) ≫ f := congrArg (fun g : L q e j F G y C ⟶ N e j ↦ g ≫ f)
        (overlapSmooth_path q e j F G y C)
      _ = l ≫ (k ≫ f) := Category.assoc _ _ _
      _ = l ≫ C.toFrame ≫ (F (f y)).toOriginal := congrArg (l ≫ ·) C.over_original
      _ = (l ≫ C.toFrame) ≫ (F (f y)).toOriginal := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ (F (f y)).toOriginal) ha.symm
  have hB : w ≫ j₀ = Spec.map b ≫ (G y).toOriginal := by
    calc
      _ = l ≫ k := overlapSmooth_path q e j F G y C
      _ = l ≫ C.toNormalizedFrame ≫ (G y).toOriginal := congrArg (l ≫ ·) C.over_normalized
      _ = (l ≫ C.toNormalizedFrame) ≫ (G y).toOriginal := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ (G y).toOriginal) hb.symm
  refine ⟨hA, hB, ?_⟩
  let A₀ := actualCanonicalAtlas_commonOpenFrames f j₀ G
  have H₀ := actualCanonicalAtlas_commonOpenAffineComparison_on_integralAffine
    f j₀ F G A₀ (f y) y (T := H) w hR z (overlapOriginalGroundTower q e j F G y C)
    (overlapNormalizedGroundTower q e j F G y C) hA hB
  have H₁ := actualCanonicalAtlas_compareOnCommonOpen_affinePath f j₀ F G (T := CommRingCat.of H) w
  let MF := actualCanonicalModuleAtlasLine F
  let MG := actualCanonicalModuleAtlasLine G
  let P := Scheme.Modules.pullback w
  let E := ((Scheme.Modules.pullbackComp w (j₀ ≫ f)).app MF).symm
  let E₀ := P.mapIso ((Scheme.Modules.pullbackComp j₀ f).app MF).symm
  let E₁ := (Scheme.Modules.pullbackComp w j₀).app MG
  let φ := actualNormalizedCanonical_compareOnOriginalSmoothComplement e j F G
  let ψ := actualCanonicalAtlas_compareOnCommonOpen f j₀ F G
  let a₀ := (Scheme.Modules.pullbackCongr hA).app MF ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F (f y) (T := H) a rfl
  let b₀ := (Scheme.Modules.pullbackCongr hB).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) b rfl
  have hφ : φ = ψ := rfl
  have h₂ := (congrArg (fun c ↦ E ≪≫ E₀ ≪≫ P.mapIso c ≪≫ E₁) hφ).trans H₁
  change a₀.inv ≫ (E ≪≫ E₀ ≪≫ P.mapIso φ ≪≫ E₁).hom ≫ b₀.hom = _
  exact (congrArg (fun c : (Scheme.Modules.pullback (w ≫ j₀ ≫ f)).obj MF ≅
      (Scheme.Modules.pullback (w ≫ j₀)).obj MG ↦ a₀.inv ≫ c.hom ≫ b₀.hom) h₂).trans H₀

set_option maxRecDepth 4200 in
set_option maxHeartbeats 7500000 in
-- Use the stock pullback coherence to compare the two real affine readouts of the same numerator.
/-- The actual affine numerator of the descended nodal comparison is
the restriction of the whole smooth canonical comparison on the
same principal conductor complement. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_numeratorPath
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let w := overlapToNormalizedSmooth q e j F G y C
    let j₀ := s q e j
    let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
    let MF := originalCanonicalPullback q e j F
    let MG := actualCanonicalModuleAtlasLine G
    E.hom.app MF ≫ (actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso
        q e j F G y C hNodal hDim).hom ≫
      (smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim).hom =
    (Scheme.Modules.pullback w).map (actualNormalizedCanonical_compareOnOriginalSmoothComplement
      e j F G).hom ≫ E.hom.app MG := by
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let w := overlapToNormalizedSmooth q e j F G y C
  let j₀ := s q e j
  let f := v e j
  let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
  let MA := actualCanonicalModuleAtlasLine F
  let MF := originalCanonicalPullback q e j F
  let MG := actualCanonicalModuleAtlasLine G
  let Fw := Scheme.Modules.pullback w
  let Fl := Scheme.Modules.pullback l
  let D := A q e j F y
  let B₀ := B q e j G y
  let R₀ := R q e j F G y C
  let H := T q e j F G y C
  let x := f y
  let := (F x).ground
  let := (G y).ground
  let := C.ground
  let := overlapGround q e j F G y C
  let := actualAffineMapAlgebra C.toFrame
  let := actualAffineMapAlgebra C.toNormalizedFrame
  let := overlapOriginalAlgebra q e j F G y C
  let := overlapNormalizedAlgebra q e j F G y C
  let := overlapOriginalTower q e j F G y C
  let := overlapNormalizedTower q e j F G y C
  let := overlapOriginalGroundTower q e j F G y C
  let := overlapNormalizedGroundTower q e j F G y C
  let := overlapOriginalEtale q e j F G y C
  let := overlapNormalizedEtale q e j F G y C
  let ALine := (F x).line
  let BLine := (G y).line
  let a₀ := CommRingCat.ofHom (algebraMap D R₀)
  let b₀ := CommRingCat.ofHom (algebraMap B₀ R₀)
  let r := CommRingCat.ofHom (algebraMap R₀ H)
  let a := CommRingCat.ofHom (algebraMap D H)
  let b := CommRingCat.ofHom (algebraMap B₀ H)
  let α₀ := (F x).toOriginal
  let β₀ := (G y).toOriginal
  let φ := actualNormalizedCanonical_compareOnOriginalSmoothComplement e j F G
  let jA := (Scheme.Modules.pullbackComp j₀ f).app MA
  let jB := (Scheme.Modules.pullbackComp w j₀).app MG
  let jC := (Scheme.Modules.pullbackComp w (j₀ ≫ f)).app MA
  let jK := (Scheme.Modules.pullbackComp k f).app MA
  let jL := (Scheme.Modules.pullbackComp l (k ≫ f)).app MA
  let h := overlapSmooth_path q e j F G y C
  let hT : w ≫ j₀ ≫ f = l ≫ k ≫ f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h).trans (Category.assoc _ _ _))
  let ARead := Fl.mapIso (originalNodalFrameReadout q e j F G y C) ≪≫
    localizedAffineFrameReadout (D := D) (E := R₀) (H := H) ALine.coefficientModule
  let BRead := Fl.mapIso (normalizedNodalFrameReadout q e j F G y C) ≪≫
    localizedAffineFrameReadout (D := B₀) (E := R₀) (H := H) BLine.coefficientModule
  let η := (tilde.functor (CommRingCat.of H)).mapIso (ALine.extensionCompare (T := H) BLine).val.toModuleIso
  let Q := smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim
  obtain ⟨hA, hB, hCompare⟩ := actualNormalizedCanonicalAffineNodalData_smoothOverlap_numeratorReadout
    q e j F G y C
  let AR := (Scheme.Modules.pullbackCongr hA).app MA ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := H) a rfl
  let BR := (Scheme.Modules.pullbackCongr hB).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) b rfl
  let hA₀ : k ≫ f = Spec.map a₀ ≫ α₀ := C.over_original.trans
    (congrArg (· ≫ α₀) (actualAffineMapAlgebra_SpecMap C.toFrame)).symm
  let hB₀ : k = Spec.map b₀ ≫ β₀ := C.over_normalized.trans
    (congrArg (· ≫ β₀) (actualAffineMapAlgebra_SpecMap C.toNormalizedFrame)).symm
  let a₁ := (Scheme.Modules.pullbackCongr hA₀).app MA ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := R₀) a₀ rfl
  let b₁ := (Scheme.Modules.pullbackCongr hB₀).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := R₀) b₀ rfl
  have ha₀ : originalNodalFrameReadout q e j F G y C = jK ≪≫ a₁ := by
    let A₀ := (Scheme.Modules.pullbackCongr hA₀).app MA
    change jK ≪≫ A₀ ≪≫ (actualCanonicalModuleAtlasLine_affineFrameScalarIso F x (algebraMap D R₀) ≪≫
      (tilde.functor R₀).mapIso (affineCoefficientTensorIso (algebraMap D R₀) rfl ALine.coefficientModule)) =
        jK ≪≫ a₁
    exact congrArg (fun t ↦ jK ≪≫ A₀ ≪≫ t)
      (actualCanonicalModuleAtlasLine_affineFrameScalarIso_tensor F x (algebraMap D R₀) rfl)
  have hb₀ : normalizedNodalFrameReadout q e j F G y C = b₁ := by
    let B₁ := (Scheme.Modules.pullbackCongr hB₀).app MG
    change B₁ ≪≫ (actualCanonicalModuleAtlasLine_affineFrameScalarIso G y (algebraMap B₀ R₀) ≪≫
      (tilde.functor R₀).mapIso (affineCoefficientTensorIso (algebraMap B₀ R₀) rfl BLine.coefficientModule)) = b₁
    exact congrArg (fun t ↦ B₁ ≪≫ t)
      (actualCanonicalModuleAtlasLine_affineFrameScalarIso_tensor G y (algebraMap B₀ R₀) rfl)
  let ha : l ≫ k ≫ f = Spec.map (a₀ ≫ r) ≫ α₀ := by
    rw [hA₀, Spec.map_comp, Category.assoc] <;> rfl
  let hb : l ≫ k = Spec.map (b₀ ≫ r) ≫ β₀ := by
    rw [hB₀, Spec.map_comp, Category.assoc] <;> rfl
  let AL := (Scheme.Modules.pullbackCongr ha).app MA ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := H) (a₀ ≫ r)
      (IsScalarTower.algebraMap_eq D R₀ H).symm
  let BL := (Scheme.Modules.pullbackCongr hb).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) (b₀ ≫ r)
      (IsScalarTower.algebraMap_eq B₀ R₀ H).symm
  have haL : jL.symm ≪≫ Fl.mapIso a₁ ≪≫
      localizedAffineFrameReadout (D := D) (E := R₀) (H := H) ALine.coefficientModule = AL :=
    actualCanonicalModuleAtlasLine_affineFrameTensorIso_refine (T := R₀) (U := H) F x (k ≫ f) hA₀
  have hbL : ((Scheme.Modules.pullbackComp l k).app MG).symm ≪≫ Fl.mapIso b₁ ≪≫
      localizedAffineFrameReadout (D := B₀) (E := R₀) (H := H) BLine.coefficientModule = BL :=
    actualCanonicalModuleAtlasLine_affineFrameTensorIso_refine (T := R₀) (U := H) G y k hB₀
  have hARead : ARead = Fl.mapIso jK ≪≫ jL ≪≫ AL := by
    dsimp only [ARead]
    rw [ha₀, Fl.mapIso_trans, ← haL]
    simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  have hBRead : BRead = (Scheme.Modules.pullbackComp l k).app MG ≪≫ BL := by
    dsimp only [BRead]
    rw [hb₀, ← hbL, Iso.self_symm_id_assoc]
  have haR : (Scheme.Modules.pullbackCongr hT).app MA ≪≫ AL = AR := by
    let h₁ : a₀ ≫ r = a := CommRingCat.hom_ext (IsScalarTower.algebraMap_eq D R₀ H).symm
    let h₂ := congrArg (fun c ↦ Spec.map c ≫ α₀) h₁
    let h₃ := hT.trans ha
    have hCongr : (Scheme.Modules.pullbackCongr h₂).app MA ≪≫
        actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := H) a rfl =
        actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := H) (a₀ ≫ r)
          (IsScalarTower.algebraMap_eq D R₀ H).symm :=
      actualCanonicalModuleAtlasLine_affineFrameTensorIso_congr F x h₁ _ _
    change (Scheme.Modules.pullbackCongr hT).app MA ≪≫
      (Scheme.Modules.pullbackCongr ha).app MA ≪≫ _ = AR
    rw [← Iso.trans_assoc, actualPullbackCongr_app_trans hT ha MA, ← hCongr, ← Iso.trans_assoc,
      actualPullbackCongr_app_trans h₃ h₂ MA]
  have hbR : (Scheme.Modules.pullbackCongr h).app MG ≪≫ BL = BR := by
    let h₁ : b₀ ≫ r = b := CommRingCat.hom_ext (IsScalarTower.algebraMap_eq B₀ R₀ H).symm
    let h₂ := congrArg (fun c ↦ Spec.map c ≫ β₀) h₁
    let h₃ := h.trans hb
    have hCongr : (Scheme.Modules.pullbackCongr h₂).app MG ≪≫
        actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) b rfl =
        actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := H) (b₀ ≫ r)
          (IsScalarTower.algebraMap_eq B₀ R₀ H).symm :=
      actualCanonicalModuleAtlasLine_affineFrameTensorIso_congr G y h₁ _ _
    change (Scheme.Modules.pullbackCongr h).app MG ≪≫
      (Scheme.Modules.pullbackCongr hb).app MG ≪≫ _ = BR
    rw [← Iso.trans_assoc, actualPullbackCongr_app_trans h hb MG, ← hCongr, ← Iso.trans_assoc,
      actualPullbackCongr_app_trans h₃ h₂ MG]
  have hSource : E.app MF ≪≫ ARead = Fw.mapIso jA ≪≫ jC ≪≫ AR := by
    calc
      _ = (E.app MF ≪≫ Fl.mapIso jK ≪≫ jL) ≪≫ AL := by
        rw [hARead]
        simp only [Iso.trans_assoc]
      _ = _ := by
        rw [actualCanonicalAtlas_overlap_sourcePath f k l j₀ w h MA]
        simp only [Iso.trans_assoc, haR] <;> rfl
  have hTarget : E.app MG ≪≫ BRead = jB ≪≫ BR := by
    rw [hBRead]
    change (jB ≪≫ (Scheme.Modules.pullbackCongr h).app MG ≪≫
      ((Scheme.Modules.pullbackComp l k).app MG).symm) ≪≫ (Scheme.Modules.pullbackComp l k).app MG ≪≫ BL = _
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, hbR]
  have hMid : ((Fw.mapIso jA) ≪≫ jC ≪≫ AR).hom ≫ η.hom = (Fw.mapIso φ).hom ≫ jB.hom ≫ BR.hom := by
    change AR.inv ≫ (jC.symm ≪≫ Fw.mapIso jA.symm ≪≫ Fw.mapIso φ ≪≫ jB).hom ≫ BR.hom = η.hom at hCompare
    rw [← hCompare]
    simp only [Iso.trans_hom, Iso.symm_hom, Fw.mapIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← Fw.map_comp_assoc]
  change E.hom.app MF ≫ (ARead ≪≫ η ≪≫ BRead.symm ≪≫ Q.symm).hom ≫ Q.hom =
    Fw.map φ.hom ≫ E.hom.app MG
  apply (cancel_mono BRead.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = (E.app MF ≪≫ ARead).hom ≫ η.hom := (Category.assoc _ _ _).symm
    _ = (Fw.mapIso φ).hom ≫ jB.hom ≫ BR.hom := by rw [hSource, hMid]
    _ = _ := by rw [← Iso.trans_hom jB BR, ← hTarget] <;> rfl

set_option maxRecDepth 2850 in
set_option maxHeartbeats 3750000 in
-- Combine the actual numerator comparison with the literal intrinsic conductor evaluation.
/-- Agreement of the actual canonical numerator in the original
principal overlap gives agreement of the genuine conductor-twisted
comparisons over the same original pullback square. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_twistPath_of_numerator
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hNum :
      let k := u q e j F G y C
      let l := ℓ q e j F G y C
      let w := overlapToNormalizedSmooth q e j F G y C
      let j₀ := s q e j
      let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
      let MF := originalCanonicalPullback q e j F
      let MG := actualCanonicalModuleAtlasLine G
      E.hom.app MF ≫ (actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso
          q e j F G y C hNodal hDim).hom ≫
        (smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim).hom =
      (Scheme.Modules.pullback w).map (actualNormalizedCanonical_compareOnOriginalSmoothComplement
        e j F G).hom ≫ E.hom.app MG) :
    let k := u q e j F G y C
    let l := ℓ q e j F G y C
    let w := overlapToNormalizedSmooth q e j F G y C
    let j₀ := s q e j
    let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
    let MF := originalCanonicalPullback q e j F
    let H := actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G)
    E.hom.app MF ≫ (Scheme.Modules.pullback l).map
      (actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim).hom =
        (Scheme.Modules.pullback w).map
          (actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement
            q e j F G hNodal hDim).hom ≫ E.hom.app H := by
  let k := u q e j F G y C
  let l := ℓ q e j F G y C
  let w := overlapToNormalizedSmooth q e j F G y C
  let j₀ := s q e j
  let E := inverseImagePathIso k l j₀ w (overlapSmooth_path q e j F G y C)
  let MF := originalCanonicalPullback q e j F
  let MG := actualCanonicalModuleAtlasLine G
  let H := actualNormalizedComponentConductorTwist q e j MG
  let Fw := Scheme.Modules.pullback w
  let Fl := Scheme.Modules.pullback l
  let V := (Scheme.Modules.pullback j₀).obj MG
  let I := ideal (d q e j)
  let b := actualClosedIdeal_pullbackUnit_of_disjoint (d q e j) j₀
    (actualNormalizedComponent_smoothComplement_disjoint_conductor q e j)
  let B := unitSourceIso _ b V
  let a := comparison j₀ I MG
  let : IsIso a := actualNormalizedComponentConductorTwist_homComparison_isIso
    q e j hNodal hDim j₀ MG
  let m := a ≫ B.hom
  let num := actualNormalizedCanonical_compareOnOriginalSmoothComplement e j F G
  let T₀ := actualNormalizedCanonicalConductorTwist_compareOnSmoothComplement q e j F G hNodal hDim
  let L₀ := actualNormalizedCanonicalAffineNodalData_smoothOverlapCanonicalIso q e j F G y C hNodal hDim
  let Q := smoothOverlapConductorEvaluationIso q e j F G y C hNodal hDim
  let η := actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim
  have hL : Fl.map η.hom = L₀.hom := congrArg Iso.hom
    (actualNormalizedCanonicalAffineNodalData_sheafIso_smoothOverlap q e j F G y C hNodal hDim)
  have hR : T₀.hom ≫ m = num.hom := by
    have h : T₀ = num ≪≫ B.symm ≪≫ (asIso a).symm := by
      change num ≪≫ (homUnitIso _ V).symm ≪≫ (homIso _ b (Iso.refl V)).symm ≪≫
        (asIso a).symm = _
      rfl
    rw [h]
    change (num.hom ≫ B.inv ≫ (asIso a).inv) ≫ (asIso a).hom ≫ B.hom = num.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hQ : E.hom.app H ≫ Q.hom = Fw.map m ≫ E.hom.app MG :=
    actualNormalizedCanonicalAffineNodalData_smoothOverlap_conductorPath q e j F G y C hNodal hDim
  change E.hom.app MF ≫ Fl.map η.hom = Fw.map T₀.hom ≫ E.hom.app H
  apply (cancel_mono Q.hom).1
  simp only [Category.assoc]
  rw [hL, hQ, ← Fw.map_comp_assoc, hR]
  exact hNum

/-- The section ring of the actual normalized affine comparison
chart. -/
abbrev actualNormalizedCanonicalAffineNodalData_chartRing := R q e j F G y C

/-- The actual normalized affine comparison chart map. -/
abbrev actualNormalizedCanonicalAffineNodalData_chartMap := u q e j F G y C

/-- The literal principal refinement of the actual normalized affine
comparison chart. -/
abbrev actualNormalizedCanonicalAffineNodalData_principalRefinement := ℓ q e j F G y C

/-- The actual principal refinement mapped to the genuine whole
smooth complement. -/
abbrev actualNormalizedCanonicalAffineNodalData_principalToSmooth :=
  overlapToNormalizedSmooth q e j F G y C

/-- The two actual open-immersion paths from the principal overlap
to the normalized component coincide. -/
theorem actualNormalizedCanonicalAffineNodalData_principalToSmooth_comp :
    actualNormalizedCanonicalAffineNodalData_principalToSmooth q e j F G y C ≫ s q e j =
      actualNormalizedCanonicalAffineNodalData_principalRefinement q e j F G y C ≫
        actualNormalizedCanonicalAffineNodalData_chartMap q e j F G y C :=
  overlapSmooth_path q e j F G y C

set_option maxHeartbeats 1650000 in
-- The frame is the literal basis vector in the original extended canonical module.
/-- The genuine normalized affine chart carries the actual frame of
the pullback of the original canonical module. -/
def actualNormalizedCanonicalAffineNodalData_chartMapFrame :
    let R₀ := actualNormalizedCanonicalAffineNodalData_chartRing q e j F G y C
    let k := actualNormalizedCanonicalAffineNodalData_chartMap q e j F G y C
    unit (Spec R₀) ≅ (Scheme.Modules.pullback k).obj (originalCanonicalPullback q e j F) := by
  let x := v e j y
  let := (F x).ground
  let := actualAffineMapAlgebra C.toFrame
  let R₀ := R q e j F G y C
  let e₀ := (tildeSelf (R := R₀)).symm ≪≫
    (tilde.functor R₀).mapIso (extensionFrame (T := R₀) (F x).frame).toModuleIso
  exact e₀ ≪≫ (originalNodalFrameReadout q e j F G y C).symm

end WP.AlgebraicGeometry.MarkedCurves
