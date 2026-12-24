import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback

/-! A single nonempty actual affine chart detects framed line maps
on the original integral curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {M N : X.Modules} (W : X.Opens)

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev Wunit := SheafOfModules.unit (X.ringCatSheaf.over W)

/-- The original coefficient of a morphism between actual local
frames is evaluated in the literal original section ring. -/
def actualSingleFrameMorphismCoefficient (a : M.over W ≅ Wunit W)
    (b : N.over W ≅ Wunit W) (φ : M ⟶ N) : Γ(X, W) :=
  actualOpenUnitMapCoefficient (a.inv ≫ φ.over W ≫ b.hom)

/-- The actual section coefficient of a composite is the product of
its original section coefficient and its original morphism coefficient. -/
theorem actualSingleFrameMorphismCoefficient_comp (a : M.over W ≅ Wunit W)
    (b : N.over W ≅ Wunit W) (s : unit X ⟶ M) (φ : M ⟶ N) :
    actualOpenFrameSections b le_rfl (Scheme.Modules.Hom.app (s ≫ φ) W (1 : Γ(X, W))) =
      actualOpenFrameSections a le_rfl (Scheme.Modules.Hom.app s W (1 : Γ(X, W))) *
        actualSingleFrameMorphismCoefficient W a b φ := by
  let ψ := a.inv ≫ φ.over W ≫ b.hom
  have h := actualOpenUnitMap_value ψ (le_rfl : W ≤ W)
    (actualOpenFrameSections a le_rfl (Scheme.Modules.Hom.app s W (1 : Γ(X, W))))
  change _ = _ * ((X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op).hom _ ) at h
  have hId : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  have hRing : (X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op)
      (actualOpenUnitMapCoefficient ψ) = actualOpenUnitMapCoefficient ψ := by
    rw [hId]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) _
  rw [hRing] at h
  change actualOpenFrameSections b le_rfl (Scheme.Modules.Hom.app φ W
    ((actualOpenFrameSections a le_rfl).symm
      (actualOpenFrameSections a le_rfl (Scheme.Modules.Hom.app s W (1 : Γ(X, W)))))) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

private theorem pullback_map_zero_of_over_zero (φ : M ⟶ N) (h : φ.over W = 0) :
    (Scheme.Modules.pullback W.ι).map φ = 0 := by
  let E := Scheme.Modules.overFunctorEquiv W
  let S := Scheme.Modules.restrictFunctor W.ι
  have hR : S.map φ = 0 := by
    apply (cancel_epi (E.hom.app M)).mp
    rw [← E.hom.naturality, comp_zero]
    change (Scheme.Modules.overEquiv W).functor.map (φ.over W) ≫ _ = _
    rw [h, Functor.map_zero, zero_comp]
  let F := Scheme.Modules.restrictFunctorIsoPullback W.ι
  apply (cancel_epi (F.hom.app M)).mp
  rw [← F.hom.naturality, hR, zero_comp, comp_zero]

/-- A vanishing coefficient on a genuine dense framed open forces
the whole original line morphism to vanish. -/
theorem actualSingleFrameMorphism_eq_zero_of_coefficient_zero
    [IsReduced X] [QuasiCompact W.ι] (hDense : Dense (W : Set X))
    (a : M.over W ≅ Wunit W) (b : N.over W ≅ Wunit W)
    {ι : Type} (P : ι → X.Opens) (hP : iSup P = ⊤)
    (A : ∀ i, unit (P i).toScheme ≅ (Scheme.Modules.pullback (P i).ι).obj M)
    (B : ∀ i, unit (P i).toScheme ≅ (Scheme.Modules.pullback (P i).ι).obj N)
    (φ : M ⟶ N) (hφ : actualSingleFrameMorphismCoefficient W a b φ = 0) :
    φ = 0 := by
  let ψ := a.inv ≫ φ.over W ≫ b.hom
  have hψ : ψ = 0 := by
    ext V
    let hV := leOfHom V.unop.hom
    change ψ.val.app (op (Over.mk (homOfLE hV))) (1 : Γ(X, V.unop.left)) = 0
    rw [actualOpenUnitMap_value]
    change (1 : Γ(X, V.unop.left)) * X.presheaf.map (homOfLE hV).op
      (actualSingleFrameMorphismCoefficient W a b φ) = 0
    rw [hφ, map_zero, mul_zero]
  have hOver : φ.over W = 0 := by
    apply (cancel_epi a.inv).mp
    apply (cancel_mono b.hom).mp
    simpa only [zero_comp, comp_zero, Category.assoc] using hψ
  apply actualDenseOpen_detects_framedModuleMaps W hDense M N P hP A B
  change (Scheme.Modules.pullback W.ι).map φ = (Scheme.Modules.pullback W.ι).map 0
  rw [Functor.map_zero]
  exact pullback_map_zero_of_over_zero W φ hOver

variable {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))

private abbrev G (M : X.Modules) (U : X.Opens) :=
  ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)

/-- The ground-linear evaluation on the given actual frame. -/
def actualSingleFrameGlobalSectionCoefficient (b : N.over W ≅ Wunit W) :
    letI := (affineGroundConstants q W).hom.toAlgebra
    G q N ⊤ →ₗ[K] Γ(X, W) := by
  letI := (affineGroundConstants q W).hom.toAlgebra
  let R := ((affineGroundModuleSheafFunctor q).obj N).obj.map
    (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op
  let e : G q N W →ₗ[K] Γ(X, W) :=
    { toFun := fun z => actualOpenFrameSections b le_rfl z
      map_add' := fun x y => (actualOpenFrameSections b le_rfl).map_add x y
      map_smul' := fun k z => by
        rw [affineGroundModuleSheafFunctor_smul]
        exact (actualOpenFrameSections b le_rfl).map_smul (affineGroundConstants q W k) z }
  exact e.comp R.hom

/-- Evaluating a whole original unit-source map in an actual frame
is the value of that map on the original local unit. -/
theorem actualSingleFrameGlobalSectionCoefficient_unitSection (b : N.over W ≅ Wunit W)
    (s : unit X ⟶ N) :
    letI := (affineGroundConstants q W).hom.toAlgebra
    actualSingleFrameGlobalSectionCoefficient W q b (actualGlobalUnitSectionEquiv N s) =
      actualOpenFrameSections b le_rfl (Scheme.Modules.Hom.app s W (1 : Γ(X, W))) := by
  change actualOpenFrameSections b le_rfl
    (N.val.map (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op
      (Scheme.Modules.Hom.app s ⊤ (1 : Γ(X, ⊤)))) = _
  have h := PresheafOfModules.naturality_apply s.val
    (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op (1 : Γ(X, ⊤))
  change Scheme.Modules.Hom.app s W
    (X.presheaf.map (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op 1) = _ at h
  rw [map_one] at h
  exact congrArg (actualOpenFrameSections b le_rfl) h.symm

end WP.AlgebraicGeometry.MarkedCurves
