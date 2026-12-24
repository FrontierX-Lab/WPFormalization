import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineNodalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineFrameSheafReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealAffinePullbackFrame

/-! The descended affine comparison gives the actual canonical and
conductor module isomorphism on the original normalized neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev d := actualNormalizedComponentConductorι q e j

variable [(N e j).IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y) (y : N e j)
  (C : ActualNormalizedCanonicalAffineNodalData q e j F G y)

private abbrev O := C.openSet.val
private abbrev R := Γ((O q e j F G y C).toScheme, ⊤)
private abbrev u : Spec (R q e j F G y C) ⟶ N e j :=
  let _ : IsAffine (O q e j F G y C).toScheme := C.openSet.property
  (O q e j F G y C).toScheme.isoSpec.inv ≫ (O q e j F G y C).ι

set_option maxHeartbeats 1200000 in
-- Transport the original Cartier equation through the affine section ring equivalence.
open WP.Geometry.SectionConormal.Comparison WP.Geometry.SectionConormal.BaseChange
  WP.Geometry.GlobalConormal in
/-- The actual conductor frame on the normalized affine nodal chart,
with its inclusion evaluated at the specified regular generator. -/
def actualNormalizedCanonicalAffineNodalData_conductorFrame
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let S := R q e j F G y C
    let U := Spec S
    let k := u q e j F G y C
    {t : unit U ≅ (Scheme.Modules.pullback k).obj (ideal (d q e j)) //
      unitCoefficient (t.hom ≫ (Scheme.Modules.pullback k).map (inclusion (d q e j)) ≫
        (unitPullbackIso k).hom) =
        (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm C.generator} := by
  let S := R q e j F G y C
  let U := Spec S
  let k := u q e j F G y C
  let e₀ := Scheme.ΓSpecIso S
  let β := e₀.commRingCatIsoToRingEquiv
  let c := β.symm C.generator
  have hc : ((d q e j).ker.comap k).ideal ⟨⊤, isAffineOpen_top U⟩ = Ideal.span {c} := by
    let I := ((d q e j).ker.comap k).ideal ⟨⊤, isAffineOpen_top U⟩
    have H : I.map β.toRingHom = Ideal.span {C.generator} := C.trueIdeal
    exact (Ideal.comap_map_of_bijective β β.bijective (I := I)).symm.trans
      ((congrArg (Ideal.comap β.toRingHom) H).trans (span_comap_equiv β C.generator))
  have hcLeft : IsLeftRegular c := by
    intro r s h
    apply β.injective
    apply C.regular.left
    change β.symm C.generator * r = β.symm C.generator * s at h
    simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg β h
  have hcReg : IsRegular c := ⟨hcLeft, hcLeft.right_of_commute (fun _ ↦ Commute.all _ _)⟩
  exact Classical.indefiniteDescription _
    (actualCartierIdeal_affinePullbackFrame (d q e j) k
      (actualNormalizedComponentConductor_effectiveCartier q e j hNodal hDim) c hc hcReg)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2250000 in
-- Compose the actual associated affine modules with the literal inclusion of the original conductor.
/-- The descended comparison acts on the actual source and
normalized canonical sheaves on the same genuine affine open. -/
def actualNormalizedCanonicalAffineNodalData_sheafIso
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let M := (Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)
    let L := actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G)
    (Scheme.Modules.pullback (u q e j F G y C)).obj M ≅
      (Scheme.Modules.pullback (u q e j F G y C)).obj L := by
  let x := v e j y
  let A := (F x).ring
  let B := (G y).ring
  let S := R q e j F G y C
  let U := Spec S
  let k := u q e j F G y C
  let _ := C.ground
  let _ := (F x).ground
  let _ := (G y).ground
  let _ : Algebra A S := actualAffineMapAlgebra C.toFrame
  let α := algebraMap A S
  let a := (F x).toOriginal
  let b := (G y).toOriginal
  let _ : IsOpenImmersion k := inferInstance
  let _ : IsOpenImmersion (C.toNormalizedFrame ≫ b) :=
    C.over_normalized ▸ inferInstanceAs (IsOpenImmersion k)
  let _ : IsOpenImmersion C.toNormalizedFrame := IsOpenImmersion.of_comp C.toNormalizedFrame b
  let _ : Algebra B S := actualAffineMapAlgebra C.toNormalizedFrame
  let _ : Algebra.Etale B S := actualAffineMapAlgebra_etale C.toNormalizedFrame
  let ζ := algebraMap B S
  have hA : Spec.map (CommRingCat.ofHom α) ≫ a = k ≫ v e j :=
    (congrArg (· ≫ a) (Spec.map_preimage C.toFrame)).trans C.over_original.symm
  have hB : Spec.map (CommRingCat.ofHom ζ) ≫ b = k :=
    (congrArg (· ≫ b) (Spec.map_preimage C.toNormalizedFrame)).trans C.over_normalized.symm
  let _ : IsScalarTower K B S := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    have h := congrArg (· ≫ (v e j ≫ q)) hB
    rw [Category.assoc, (G y).projection_eq, ← Spec.map_comp] at h
    exact (ConcreteCategory.congr_hom (Spec.map_injective (h.trans C.over_ground)) c).symm
  let _ : SmoothOfRelativeDimension 1 (v e j ≫ q) := by
    rw [v, Category.assoc]
    exact actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  have hSmooth : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
    rw [← C.over_ground]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (k ≫ v e j ≫ q))
  let Ls : ActualRelativeAffineCanonicalLine K S := .smooth hSmooth
  let M := actualCanonicalModuleAtlasLine F
  let P := actualCanonicalModuleAtlasLine G
  let Z := (Scheme.Modules.pullback k).obj P
  let E₀ := (Scheme.Modules.pullbackComp k (v e j)).app M ≪≫
    (Scheme.Modules.pullbackCongr hA.symm).app M ≪≫
    actualCanonicalModuleAtlasLine_affineFrameScalarIso F x α
  let eSource := WP.AlgebraicGeometry.affineCoefficientExtension_obj
    (S := S) (F x).line.coefficientModule
  let E₁ := (AlgebraicGeometry.tilde.functor S).mapIso
    (eqToIso eSource ≪≫ C.comparison.toModuleIso)
  let t := (actualNormalizedCanonicalAffineNodalData_conductorFrame q e j F G y C
    hNodal hDim).val
  let _ : IsIso (comparison k (actualNormalizedComponentConductorIdealModule q e j) P) :=
    actualNormalizedComponentConductorTwist_homComparison_isIso q e j hNodal hDim k P
  let E₂ := asIso (comparison k (actualNormalizedComponentConductorIdealModule q e j) P) ≪≫
    homIso U t.symm (Iso.refl Z) ≪≫ homUnitIso U Z
  let eN := ((G y).line.extensionCompare (T := S) Ls).val ≪≫ₗ TensorProduct.lid S Ω[S⁄K]
  let eN₀ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj
    (S := S) (G y).line.coefficientModule)
  let E₃ := (Scheme.Modules.pullbackCongr hB.symm).app P ≪≫
    actualCanonicalModuleAtlasLine_affineFrameScalarIso G y ζ ≪≫
    (AlgebraicGeometry.tilde.functor S).mapIso (eN₀ ≪≫ eN.toModuleIso)
  exact E₀ ≪≫ E₁ ≪≫ E₃.symm ≪≫ E₂.symm

/-- The explicit descended comparison supplies an isomorphism
on the original normalized affine neighborhood. -/
theorem actualNormalizedCanonicalAffineNodalData_sheafComparison
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let M := (Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)
    let L := actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G)
    Nonempty ((Scheme.Modules.pullback (u q e j F G y C)).obj M ≅
      (Scheme.Modules.pullback (u q e j F G y C)).obj L) :=
  ⟨actualNormalizedCanonicalAffineNodalData_sheafIso q e j F G y C hNodal hDim⟩

end WP.AlgebraicGeometry.MarkedCurves
