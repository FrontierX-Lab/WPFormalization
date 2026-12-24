import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedOrderedCech
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! The original augmentation of the structure Čech complex commutes with
the actual section pullback and scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open WP.Geometry WP.Geometry.ModuleHomSheaf.UnitPullback WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))

private abbrev O (T : Scheme.{0}) := SheafOfModules.unit T.ringCatSheaf

/-- The exact original pullback on structure sections is the scheme's
ordinary map on functions. -/
theorem actualGroundPullbackUnitSection_eq (U : X.Opens) (s : Γ(X, U)) :
    actualGroundPullbackSection q p g h (O X) (O Y) (unitPullbackIso g).hom U s = g.app U s := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction g
  have hu : E.homEquiv _ _ (unitPullbackIso g).hom =
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  change (E.homEquiv _ _ (unitPullbackIso g).hom).app U s = _
  rw [hu]
  rfl

include h in
private theorem constants_appTop :
    GroundSections.constants q ≫ g.appTop = CommRingCat.ofHom (algebraMap R K) ≫
      GroundSections.constants p := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hc : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ u.appTop =
      CommRingCat.ofHom (algebraMap R K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of K)).hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [GroundSections.constants_naturality, h, GroundSections.constants,
    Scheme.Hom.comp_appTop, ← Category.assoc, hc, Category.assoc]
  rfl

variable {m : ℕ} (U : Fin m → X.Opens)

/-- Actual affine scalar extension of the augmentation has the same value
as the original constant cochain on the pulled-back cover. -/
theorem actualStructureOrderedCechAugmentation_baseChange (z : K ⊗[R] R) :
    actualGroundPullbackOrderedCechTensor q p g h (O X) (O Y) (unitPullbackIso g).hom U 0
        (AlgebraTensorModule.lTensor K K (actualStructureOrderedCechAugmentation q U) z) =
      actualStructureOrderedCechAugmentation p (g ⁻¹ᵁ U ·) (AlgebraTensorModule.rid R K K z) := by
  induction z using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul k r =>
    let T := actualGroundPullbackOrderedCechTensor q p g h (O X) (O Y) (unitPullbackIso g).hom U 0
    have hT : T (k ⊗ₜ[R] actualStructureOrderedCechAugmentation q U r) =
        k • T ((1 : K) ⊗ₜ[R] actualStructureOrderedCechAugmentation q U r) := by
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
    rw [AlgebraTensorModule.lTensor_tmul, hT, AlgebraTensorModule.rid_tmul]
    change k • T ((1 : K) ⊗ₜ[R]
        actualFiniteOrderedCech_topCochain _ U (GroundSections.constants q r)) = _
    rw [actualGroundPullbackOrderedCechTensor_topCochain, actualGroundPullbackUnitSection_eq]
    have hs := ConcreteCategory.congr_hom (constants_appTop q p g h) r
    change g.app ⊤ (GroundSections.constants q r) =
      GroundSections.constants p (algebraMap R K r) at hs
    rw [hs]
    change k • actualStructureOrderedCechAugmentation p (g ⁻¹ᵁ U ·) (algebraMap R K r) =
      actualStructureOrderedCechAugmentation p (g ⁻¹ᵁ U ·) (r • k)
    rw [← map_smul, smul_eq_mul, Algebra.smul_def, mul_comm k]

end WP.AlgebraicGeometry.MarkedCurves
