import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleSections

/-! Scalar comparison for the literal sections on two affine opens of the same scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)

private abbrev f := X.presheaf.map (homOfLE h).op
private abbrev a := hU.fromSpec
private abbrev b := hV.fromSpec

include hU hV in
private theorem scalarComparisonIsOpenImmersion : IsOpenImmersion (Spec.map (f h)) :=
  affineOpenCoefficientRestriction_isOpenImmersion hU hV h

private def affineOpenModuleRestrictIso :
    letI : IsOpenImmersion (Spec.map (f h)) := scalarComparisonIsOpenImmersion hU hV h
    (M.restrict (a hU)).restrict (Spec.map (f h)) ≅ M.restrict (b hV) := by
  letI : IsOpenImmersion (Spec.map (f h)) := scalarComparisonIsOpenImmersion hU hV h
  exact ((Scheme.Modules.restrictFunctorComp (Spec.map (f h)) (a hU)).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (hU.map_fromSpec hV (homOfLE h).op)).app M

/-- Extending scalars of the actual original sections agrees with the actual sections over
the smaller affine open. Both are read using the same original module sheaf. -/
def affineOpenModuleScalarComparison :
    (ModuleCat.extendScalars (openCoefficientRestriction h)).obj (ModuleCat.of Γ(X, U) Γ(M, U)) ≅
      ModuleCat.of Γ(X, V) Γ(M, V) := by
  letI : IsOpenImmersion (Spec.map (f h)) := scalarComparisonIsOpenImmersion hU hV h
  exact (ModuleCat.extendScalars (openCoefficientRestriction h)).mapIso (affineOpenModuleSections M hU).symm.toModuleIso ≪≫
    affineQuasicoherentSectionScalarChange (f h) (M.restrict (a hU)) ≪≫
    moduleSpecΓFunctor.mapIso (affineOpenModuleRestrictIso M hU hV h) ≪≫
    (affineOpenModuleSections M hV).toModuleIso

private theorem actualOpenScalarComparison_tmul_transport (x : Γ(M, U)) :
    let : IsOpenImmersion (Spec.map (f h)) := scalarComparisonIsOpenImmersion hU hV h
    let M₀ := M.restrict (a hU)
    let m := (affineOpenModuleSections M hU).symm x
    let k := Scheme.Modules.restrictAdjunction (Spec.map (f h))
    (affineOpenModuleScalarComparison M hU hV h).hom
      ((1 : Γ(X, V)) ⊗ₜ[Γ(X, U), openCoefficientRestriction h] x) =
    affineOpenModuleSections M hV
      ((moduleSpecΓFunctor.map (affineOpenModuleRestrictIso M hU hV h).hom)
        ((moduleSpecΓFunctor.map (k.unit.app M₀) ≫
          (affinePushforwardGlobalSectionsIso (f h)).hom.app (M₀.restrict (Spec.map (f h)))) m)) := by
  let : IsOpenImmersion (Spec.map (f h)) := scalarComparisonIsOpenImmersion hU hV h
  let M₀ := M.restrict (a hU)
  let e := (affineOpenModuleSections M hU).symm.toModuleIso
  have he := affineQuasicoherentSectionScalarChange_unit (f h) M₀ (e.hom x)
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at he
  change affineOpenModuleSections M hV
    ((moduleSpecΓFunctor.map (affineOpenModuleRestrictIso M hU hV h).hom)
      ((affineQuasicoherentSectionScalarChange (f h) M₀).hom
        ((ModuleCat.extendScalars (openCoefficientRestriction h)).map e.hom
          ((1 : Γ(X, V)) ⊗ₜ[Γ(X, U), openCoefficientRestriction h] x)))) = _
  rw [ModuleCat.ExtendScalars.map_tmul, he]
  rfl

/-- The actual affine scalar comparison sends each original section to its
literal restriction on the smaller open. -/
theorem affineOpenModuleScalarComparison_one_tmul (x : Γ(M, U)) :
    (affineOpenModuleScalarComparison M hU hV h).hom
      ((1 : Γ(X, V)) ⊗ₜ[Γ(X, U), openCoefficientRestriction h] x) = openModuleRestriction M h x := by
  rw [actualOpenScalarComparison_tmul_transport]
  let aU := a hU
  let bV := b hV
  let φ := Spec.map (f h)
  let : IsOpenImmersion φ := scalarComparisonIsOpenImmersion hU hV h
  let M₀ := M.restrict aU
  let m := (affineOpenModuleSections M hU).symm x
  have hx : affineOpenModuleSections M hU m = x :=
    (affineOpenModuleSections M hU).apply_symm_apply x
  have hU' : aU ''ᵁ ⊤ = U := aU.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hV' : bV ''ᵁ ⊤ = V := bV.image_top_eq_opensRange.trans hV.opensRange_fromSpec
  have hφ : φ ≫ aU = bV := hU.map_fromSpec hV (homOfLE h).op
  have hW : aU ''ᵁ (φ ''ᵁ ⊤) ≤ aU ''ᵁ ⊤ := aU.image_mono (by exact le_top)
  let r₀ := (homOfLE hW).op
  let rU := (eqToHom hU'.symm).op
  have hRead : M.presheaf.map rU m = x := hx
  change M.presheaf.map (eqToHom hV'.symm).op
    (((affineOpenModuleRestrictIso M hU hV h).hom.app ⊤)
      (M.presheaf.map r₀ m)) = M.presheaf.map (homOfLE h).op x
  rw [← hRead]
  change M.presheaf.map (eqToHom hV'.symm).op
    (((Scheme.Modules.restrictFunctorCongr hφ).hom.app M).app ⊤
      (((Scheme.Modules.restrictFunctorComp φ aU).inv.app M).app ⊤
        (M.presheaf.map r₀ m))) = _
  let eC : (φ ≫ aU) ''ᵁ ⊤ = aU ''ᵁ (φ ''ᵁ ⊤) := Scheme.Hom.comp_image φ aU ⊤
  let eD : bV ''ᵁ ⊤ = (φ ≫ aU) ''ᵁ ⊤ := by
    ext y
    change y ∈ Set.image bV Set.univ ↔ y ∈ Set.image (φ ≫ aU) Set.univ
    rw [hφ]
  let rC := (eqToHom eC).op
  let rD := (eqToHom eD).op
  let rV := (eqToHom hV'.symm).op
  change M.presheaf.map rV (M.presheaf.map rD (M.presheaf.map rC (M.presheaf.map r₀ m))) =
    M.presheaf.map (homOfLE h).op (M.presheaf.map rU m)
  have he : r₀ ≫ rC ≫ rD ≫ rV = rU ≫ (homOfLE h).op := Subsingleton.elim _ _
  exact congrArg (fun r : op (aU ''ᵁ ⊤) ⟶ op V => M.presheaf.map r m) he |> fun w => by
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using w

end WP.AlgebraicGeometry.MarkedCurves
