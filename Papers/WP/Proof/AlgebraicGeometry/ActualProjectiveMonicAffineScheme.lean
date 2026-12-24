import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicReducedResolution
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedKernel

/-! The genuine affine scheme of each monic equation is its original
source open, retaining the original morphism to the field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {E : X ⟶ projectiveLine K}
  (C : ActualProjectiveLineMonicPresentation E)

private abbrev j := linePolynomialChart K C.chart
private abbrev U := (j C).opensRange
private abbrev V := E ⁻¹ᵁ C.openSet
private abbrev R := Localization.Away C.coefficient
private abbrev S := Localization.Away C.polynomialCoefficient
private abbrev B₀ := Γ(X, V C)
private abbrev P₀ := AdjoinRoot C.absolutePolynomial
private abbrev π := lineStructureMorphism K

set_option maxHeartbeats 950000 in
-- Identify the actual affine chart's section ring before applying the comparison to a scalar.
private theorem lineChartGround (k : K) :
    (affineImageSectionsIso (j C)).hom (affineGroundConstants π (U C) k) = Polynomial.C k := by
  let e := affineImageSectionsIso (j C)
  have ht : (j C ≫ π).appLE ⊤ ⊤ (by simp) = (j C ≫ π).appTop := by
    change (j C ≫ π).appTop ≫
      (Spec (CommRingCat.of (Polynomial K))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (Polynomial K))).presheaf.map_id (op ⊤), Category.comp_id]
  have he : affineGroundConstants π (U C) ≫ e.hom =
      CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE,
      ht, linePolynomialChart_ground K C.chart, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
    rfl
  have hk := ConcreteCategory.congr_hom he k
  change e.hom (affineGroundConstants π (U C) k) = Polynomial.C k at hk
  exact hk

set_option maxHeartbeats 900000 in
-- The original polynomial chart isomorphism preserves the literal constants under localization.
private theorem localizationGround (k : K) :
    C.polynomialCoefficientEquiv
      (algebraMap Γ(projectiveLine K, U C) (R C) (affineGroundConstants π (U C) k)) =
      algebraMap K (S C) k := by
  rw [polynomialCoefficientEquiv, IsLocalization.ringEquivOfRingEquiv_eq]
  change algebraMap K[X] (S C)
      ((affineImageSectionsIso (j C)).hom (affineGroundConstants π (U C) k)) =
    algebraMap K (S C) k
  rw [lineChartGround]
  rfl

private abbrev basicCoeff :=
  actualAffineBasicOpenCoefficientEquiv (U C) (isAffineOpen_opensRange (j C)) C.coefficient

set_option maxHeartbeats 900000 in
-- Read the actual constants under the literal principal-open restriction.
private theorem basicCoeff_ground (k : K) :
    basicCoeff C (algebraMap Γ(projectiveLine K, U C) (R C)
      (affineGroundConstants π (U C) k)) = affineGroundConstants π C.openSet k := by
  let g := (projectiveLine K).presheaf.map
    (homOfLE ((projectiveLine K).basicOpen_le C.coefficient)).op
  let : Algebra Γ(projectiveLine K, U C) Γ(projectiveLine K,
      (projectiveLine K).basicOpen C.coefficient) := g.hom.toAlgebra
  have h₁ := (basicCoeff C).commutes (affineGroundConstants π (U C) k)
  have h₂ := ConcreteCategory.congr_hom
    (affineGroundConstants_restrict π ((projectiveLine K).basicOpen_le C.coefficient)) k
  change g (affineGroundConstants π (U C) k) = affineGroundConstants π C.openSet k at h₂
  exact h₁.trans h₂

set_option maxRecDepth 3000 in
private theorem absoluteAlgebra_apply (s : S C) :
    letI := C.absoluteAlgebra
    algebraMap (S C) (B₀ C) s =
      E.app C.openSet (basicCoeff C (C.polynomialCoefficientEquiv.symm s)) := rfl

set_option maxHeartbeats 850000 in
-- Ground constants compose with the actual map on the principal open.
private theorem groundAfterProjection (k : K) :
    E.app C.openSet (affineGroundConstants π C.openSet k) =
      affineGroundConstants (E ≫ π) (V C) k := by
  have hPull : affineGroundConstants π C.openSet ≫ E.app C.openSet =
      affineGroundConstants (E ≫ π) (V C) := by
    unfold affineGroundConstants
    rw [Category.assoc, E.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hk := ConcreteCategory.congr_hom hPull k
  exact hk

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1150000 in
-- Follow the actual coefficient and section ring maps on the two original schemes.
/-- The monic chart's absolute scalar action uses the actual ground
constants on its original source open. -/
theorem absoluteAlgebra_ground (k : K) :
    letI := C.absoluteAlgebra
    algebraMap (S C) (B₀ C) (algebraMap K (S C) k) =
      affineGroundConstants (E ≫ π) (V C) k := by
  let := C.absoluteAlgebra
  have h := C.localizationGround k
  have hS := congrArg C.polynomialCoefficientEquiv.symm h
  rw [RingEquiv.symm_apply_apply] at hS
  rw [C.absoluteAlgebra_apply, ← hS, C.basicCoeff_ground]
  exact C.groundAfterProjection k

/-- The actual field action on the original inverse-image section ring. -/
@[instance_reducible] def absoluteSourceGround : Algebra K (B₀ C) :=
  (affineGroundConstants (E ≫ π) (V C)).hom.toAlgebra

/-- The actual localized line coefficient algebra lies over the
literal field action of the original source open. -/
theorem absoluteSourceGround_tower :
    letI := C.absoluteAlgebra
    letI := C.absoluteSourceGround
    IsScalarTower K (S C) (B₀ C) := by
  let := C.absoluteAlgebra
  let := C.absoluteSourceGround
  exact IsScalarTower.of_algebraMap_eq fun k => (C.absoluteAlgebra_ground k).symm

/-- The monic equation describes the original source section ring by
an algebra isomorphism over the actual field of the curve. -/
def absoluteGroundComparison :
    letI := C.absoluteSourceGround
    P₀ C ≃ₐ[K] B₀ C := by
  let := C.absoluteAlgebra
  let := C.absoluteSourceGround
  let := C.absoluteSourceGround_tower
  exact C.absoluteComparison.restrictScalars K

variable [IsFinite E]

/-- The monic spectrum is the literal original chart of the nodal curve. -/
def absoluteSourceOpenIso : Spec (CommRingCat.of (P₀ C)) ≅ (V C).toScheme := by
  let := C.absoluteSourceGround
  let hV : IsAffineOpen (V C) :=
    ((isAffineOpen_opensRange (j C)).basicOpen C.coefficient).preimage E
  let e := C.absoluteGroundComparison.symm.toRingEquiv.toCommRingCatIso
  exact Scheme.Spec.mapIso e.op ≪≫ hV.isoSpec.symm

/-- The monic spectrum maps into the actual original curve by the
literal affine inverse-image chart morphism. -/
def absoluteSourceToOriginal : Spec (CommRingCat.of (P₀ C)) ⟶ X :=
  C.absoluteSourceOpenIso.hom ≫ (V C).ι

instance absoluteSourceToOriginal_isOpenImmersion :
    IsOpenImmersion C.absoluteSourceToOriginal := by
  unfold absoluteSourceToOriginal
  infer_instance

/-- The genuine monic spectrum maps onto exactly its original source open. -/
theorem absoluteSourceToOriginal_opensRange : C.absoluteSourceToOriginal.opensRange = V C := by
  unfold absoluteSourceToOriginal
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

set_option maxHeartbeats 850000 in
-- The literal source section ring description is over the actual field morphism.
/-- The original structural morphism on the monic affine spectrum is
the canonical actual field algebra map, without changing the source. -/
theorem absoluteSourceToOriginal_ground :
    C.absoluteSourceToOriginal ≫ E ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap K (P₀ C))) := by
  let := C.absoluteSourceGround
  let hV : IsAffineOpen (V C) :=
    ((isAffineOpen_opensRange (j C)).basicOpen C.coefficient).preimage E
  let e := C.absoluteGroundComparison
  have h := ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants (p := E ≫ π) hV
  have hComp : hV.fromSpec ≫ (E ≫ π) = Spec.map (affineGroundConstants (E ≫ π) (V C)) := by
    rw [← h, Spec.map_preimage]
  change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ hV.isoSpec.inv ≫ (V C).ι) ≫
    (E ≫ π) = _
  rw [Category.assoc, Category.assoc, ← Category.assoc hV.isoSpec.inv (V C).ι,
    hV.isoSpec_inv_ι, hComp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.symm.commutes

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
