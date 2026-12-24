import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalMarkedModel
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionStructureSheafDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureCechAugmentationBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFlatBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicAcyclicStrips

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.AlgebraicGeometry.AffineH1
open Opposite TensorProduct
open scoped TensorProduct


private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

set_option maxHeartbeats 900000 in
-- Compare the structure-module section pullback with the original ring map.
/-- Flat affine base changes of a proper map with only scalar sections
still have only scalar sections. -/
theorem flat_constants {K : Type} [CommRing K] [Algebra R K] [Module.Flat R K]
    {q : S ⟶ Spec (CommRingCat.of R)} {p : T ⟶ Spec (CommRingCat.of K)}
    {g : T ⟶ S} [IsProper q] (H : IsPullback g p q (Spec.algebraMap R K))
    (h : IsIso q.appTop) : IsIso p.appTop := by
  let f₀ : SheafOfModules.free (R := S.ringCatSheaf) PUnit ≅ unit S :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit S.ringCatSheaf)
  let _ : (unit S).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso f₀ inferInstance
  let e := actualGroundPullbackTopSectionsTensorEquiv_of_flat H (unit S) (unit T)
    (unitPullbackIso g).hom
  let c := LinearEquiv.ofBijective (actualStructureGlobalConstants q)
    (show Function.Bijective (GroundSections.constants q) from
      ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso _).inv ≫ q.appTop))
  let f := ((AlgebraTensorModule.rid R K K).symm.trans
    (AlgebraTensorModule.congr (LinearEquiv.refl K K) c)).trans e
  have hf : ⇑f = ⇑(actualStructureGlobalConstants p) := by
    funext k
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      AlgebraTensorModule.rid_symm_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
    change actualGroundPullbackSectionTensor q p g H.w (unit S) (unit T) (unitPullbackIso g).hom
      ⊤ (k ⊗ₜ[R] c 1) = _
    rw [actualGroundPullbackSectionTensor_tmul]
    change k • actualGroundPullbackSection q p g H.w (unit S) (unit T) (unitPullbackIso g).hom
      ⊤ (GroundSections.constants q 1) = _
    rw [actualGroundPullbackUnitSection_eq, map_one, map_one]
    conv_rhs => rw [← mul_one k, ← smul_eq_mul, map_smul]
    exact congrArg (fun a => k • a) (map_one (GroundSections.constants p).hom).symm
  have hb : Function.Bijective (GroundSections.constants p) := hf ▸ f.bijective
  have : IsIso ((Scheme.ΓSpecIso _).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).inv p.appTop

set_option maxHeartbeats 900000 in
-- Use the same scalar square for actual sections and native cohomology.
/-- The preimage of an affine open is acyclic after any flat affine refinement. -/
theorem chart_of_cohomology {c : S ⟶ T} {a : U ⟶ T} {i : V ⟶ S} {p : V ⟶ U}
    [IsProper c] [IsAffine U] (H : IsPullback i p c a)
    (h : IsIso p.appTop) (h₁ : letI := structureHasExt V; Subsingleton ((structureAb V).H 1)) :
    ActualContractionAcyclicChart c a := by
  intro Y _ j _
  let : IsProper p := MorphismProperty.of_isPullback H inferInstance
  let : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace p
  let : V.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let L := Γ(U, ⊤)
  let M := Γ(Y, ⊤)
  let : Algebra L M := j.appTop.hom.toAlgebra
  let : Module.Flat L M := by
    have hj := Flat.flat_appLE j (isAffineOpen_top _) (isAffineOpen_top _) le_top
    change (j.appLE ⊤ (j ⁻¹ᵁ ⊤) le_rfl).hom.Flat at hj
    rw [Scheme.Hom.appLE_eq_app] at hj
    exact hj
  have hCart : IsPullback j Y.isoSpec.hom U.isoSpec.hom (Spec.algebraMap L M) :=
    IsPullback.of_vert_isIso (CommSq.mk (ΓSpec.adjunction.unit_naturality j).symm)
  have hC := ((IsPullback.of_hasPullback c (j ≫ a)).of_right' H).paste_vert hCart
  constructor
  · have hj := flat_constants hC (by rw [Scheme.Hom.comp_appTop]; infer_instance)
    rw [Scheme.Hom.comp_appTop] at hj
    exact IsIso.of_isIso_comp_left Y.isoSpec.hom.appTop _
  · let e := nativeStructureH1_affineFlatChange hC
    have : Subsingleton (nativeAffineStructureCohomology (p ≫ U.isoSpec.hom) 1) := h₁
    exact e.toEquiv.subsingleton_congr.mp inferInstance

end WP.AlgebraicGeometry.MarkedCurves.SepTree
