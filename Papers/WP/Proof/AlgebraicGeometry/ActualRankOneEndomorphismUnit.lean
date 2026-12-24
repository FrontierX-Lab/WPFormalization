import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! The actual endomorphism sheaf of a rank-one module is the structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M : X.Modules)

private abbrev U₁ := SheafOfModules.unit X.ringCatSheaf

private def scalarEndLinear (U : X.Opens) : Γ(X, U) →ₗ[Γ(X, U)] HomSection X M M U where
  toFun r := r • (𝟙 (M.over U) : HomSection X M M U)
  map_add' r s := add_smul r s _
  map_smul' r s := mul_smul r s _

/-- The genuine structure sheaf acts by actual scalar endomorphisms. -/
def actualRankOneScalarEnd : U₁ (X := X) ⟶ homSheaf X M M where
  val.app U := by
    change ModuleCat.of Γ(X, U.unop) Γ(X, U.unop) ⟶
      ModuleCat.of Γ(X, U.unop) (HomSection X M M U.unop)
    exact ModuleCat.ofHom (scalarEndLinear M U.unop)
  val.naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let h := f.unop.le
    let s : Γ(X, U.unop) := r
    let z : Γ(X, V.unop) := X.presheaf.map f s
    change z • (𝟙 (M.over V.unop) : HomSection X M M V.unop) =
      WP.Geometry.ModuleHomSheaf.restrict X M M h
        (s • (𝟙 (M.over U.unop) : HomSection X M M U.unop))
    have hf : (homOfLE h).op = f := Subsingleton.elim _ _
    rw [restrict_smul, restrict_identity, hf]

private theorem coeff_scalar_identity {U V : X.Opens}
    (e : M.over U ≅ (U₁ (X := X)).over U) (h : V ≤ U) :
    frameCoefficientEquiv X M M e h (𝟙 (M.over V)) =
      (actualOpenFrameSections e h).symm 1 := by
  rw [frameCoefficientEquiv_apply, Category.comp_id, unitSectionEquiv_apply]
  change e.inv.val.app (op (Over.mk (𝟙 V ≫ homOfLE h))) (1 : Γ(X, V)) = _
  rw [Category.id_comp]
  rfl

private theorem coeff_scalar {U V : X.Opens}
    (e : M.over U ≅ (U₁ (X := X)).over U) (h : V ≤ U) (t : Γ(X, V)) :
    actualOpenFrameSections e h (frameCoefficientEquiv X M M e h (scalarEndLinear M V t)) =
      t := by
  change actualOpenFrameSections e h
    (frameCoefficientEquiv X M M e h (t • (𝟙 (M.over V) : HomSection X M M V))) = t
  rw [map_smul, coeff_scalar_identity M e h, map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]

set_option maxHeartbeats 1700000 in
-- Restriction to a frame reduces each scalar endomorphism to its actual coefficient.
private theorem scalarEnd_over_isIso (U : X.Opens) (e : M.over U ≅ (U₁ (X := X)).over U) :
    IsIso ((SheafOfModules.overFunctor X.ringCatSheaf U).map (actualRankOneScalarEnd M)) := by
  let j := (SheafOfModules.overFunctor X.ringCatSheaf U).map (actualRankOneScalarEnd M)
  let E := overHomFrameIso X M M e ≪≫ e
  have hj : j ≫ E.hom = 𝟙 _ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    have h := coeff_scalar M e V.unop.hom.le (t : Γ(X, V.unop.left))
    exact h
  have : IsIso (j ≫ E.hom) := by rw [hj]; infer_instance
  exact IsIso.of_isIso_comp_right j E.hom

/-- Over the actual original covering frames, the original endomorphism sheaf is
identified with the structure sheaf by its scalar action. -/
def actualRankOneEndomorphismUnitIso {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (e : ∀ i, M.over (O i) ≅ (U₁ (X := X)).over (O i)) :
    homSheaf X M M ≅ U₁ (X := X) := by
  let t := actualRankOneScalarEnd M
  have hSheaf : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map t) := by
    apply Sheaf.isIso_of_coversTop ((Opens.coversTop_iff X O).mpr hO)
    intro i
    have := scalarEnd_over_isIso M (O i) (e i)
    change IsIso ((SheafOfModules.toSheaf (X.ringCatSheaf.over (O i))).map
      ((SheafOfModules.overFunctor X.ringCatSheaf (O i)).map t))
    infer_instance
  let : IsIso t := isIso_of_reflects_iso t (SheafOfModules.toSheaf X.ringCatSheaf)
  exact (asIso t).symm

end WP.AlgebraicGeometry.MarkedCurves
