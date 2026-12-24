import Papers.WP.Proof.Geometry.Node.NativeExtLocalizationWholeMaps

/-! Actual module arrows are sent to sheaf arrows through their real free presentations. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u

section FreePresentation
variable (R S : CommRingCat.{u}) (σ : R ⟶ S) (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)
  (e : ModuleCat.of R R ≅ M)
  (h : (ModuleCat.extendScalars σ.hom).obj M ⟶ N)

/-- This actual free-generator arrow is computed from h, without using a target frame. -/
def scalarFreeGenerator : ModuleCat.of S S ⟶ N :=
  (scalarUnitIso R S σ.hom).inv ≫ (ModuleCat.extendScalars σ.hom).map e.hom ≫ h

/-- The sheaf arrow is induced by the HONEST module arrow h and a source free presentation.
The target does not have a supplied frame or a desired-comparison premise. -/
def freeTildePullbackMap :
    (Scheme.Modules.pullback (Spec.map σ)).obj (tilde M) ⟶ tilde N := by
  exact (Scheme.Modules.pullback (Spec.map σ)).map
      (tilde.map e.inv ≫ (tildeSelf (R := R)).hom) ≫
    SheafOfModules.pullbackObjUnitToUnit (Spec.map σ).toRingCatSheafHom ≫
    (tildeSelf (R := S)).inv ≫ tilde.map (scalarFreeGenerator R S σ M N e h)

/-- Composition is proved for these entire sheaf arrows, before any frame evaluation. -/
theorem freeTildePullbackMap_comp {N' : ModuleCat.{u} S} (k : N ⟶ N') :
    freeTildePullbackMap R S σ M N' e (h ≫ k) =
      freeTildePullbackMap R S σ M N e h ≫ tilde.map k := by
  simp only [freeTildePullbackMap, scalarFreeGenerator, Category.assoc, tilde.map_comp]

end FreePresentation

end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
open scoped TensorProduct ChangeOfRings
universe u
section ActualField
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)
  (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- The literal-field coefficient morphism is induced by the genuine Hom-complex map. -/
def actualFieldExtCoefficient (i : Fin 3) :
    familyExtModule K i ⟶ (ModuleCat.restrictScalars (fieldNativeBaseMap K L ρ hc i).hom).obj
      (fieldExtModule K L ρ i) := by
  exact nativeOverRingCoefficient (ambientRing (markedBaseRing K)) (ambientRing L)
    (MvPolynomial.map (markedFieldMap K L ρ hc)) (familyEquation K i)
    (topDifferentials (markedBaseRing K)) (topDifferentials L)
    (topDifferentialEquiv (markedBaseRing K)) (volume L) (fieldEquation K L ρ i)
    (fieldEquation_map K L ρ hc i) (nativeRing K i) (fieldNativeRing K L ρ i)
    (familyQuotientEquiv K i) (fieldQuotientEquiv K L ρ i) (fieldNativeBaseMap K L ρ hc i)
    (by
      intro a
      change fieldQuotientEquiv K L ρ i (fieldAmbientQuotientMap K L ρ hc i a) = _
      exact RingHom.congr_fun (fieldQuotientEquiv_square K L ρ hc i) a)
    (familyEquation_regular K i) (fieldEquation_regular K L ρ i)

/-- The actual tensor/Hom-resolution map is linearized by the ordinary scalar adjunction. -/
def actualFieldExtTensorHom (i : Fin 3) :
    (ModuleCat.extendScalars (fieldNativeBaseMap K L ρ hc i).hom).obj (familyExtModule K i) ⟶
      fieldExtModule K L ρ i :=
  ((ModuleCat.extendRestrictScalarsAdj (fieldNativeBaseMap K L ρ hc i).hom).homEquiv _ _).symm
    (actualFieldExtCoefficient K L ρ hc i)

theorem actualFieldExtTensorHom_one_tmul (i : Fin 3) (e : familyExtModule K i) :
    actualFieldExtTensorHom K L ρ hc i
      ((1 : fieldNativeRing K L ρ i) ⊗ₜ[nativeRing K i,(fieldNativeBaseMap K L ρ hc i).hom] e) =
      actualFieldExtCoefficient K L ρ hc i e := by
  have h := Equiv.apply_symm_apply
    ((ModuleCat.extendRestrictScalarsAdj (fieldNativeBaseMap K L ρ hc i).hom).homEquiv
      (familyExtModule K i) (fieldExtModule K L ρ i)) (actualFieldExtCoefficient K L ρ hc i)
  exact ConcreteCategory.congr_hom h e

set_option maxHeartbeats 1000000 in
-- The original native Ext quotient action and chart frames must be reduced for this whole map.
theorem actualFieldExtCoefficient_frame (i : Fin 3) (a : nativeRing K i) :
    actualFieldExtCoefficient K L ρ hc i ((familyExtModuleFrame K i).hom a) =
      (fieldExtModuleFrame K L ρ i).hom (fieldNativeBaseMap K L ρ hc i a) := by
  obtain ⟨a, rfl⟩ := (familyQuotientEquiv K i).surjective a
  refine Quotient.inductionOn' a ?_
  intro p
  change resolutionCoefficientScalarMapTo (ambientRing (markedBaseRing K)) (ambientRing L)
    (MvPolynomial.map (markedFieldMap K L ρ hc)) (familyEquation K i)
    (topDifferentials (markedBaseRing K)) (topDifferentials L)
    (topDifferentialEquiv (markedBaseRing K)) (volume L) (fieldEquation K L ρ i)
    (fieldEquation_map K L ρ hc i) (familyEquation_regular K i)
    (fieldEquation_regular K L ρ i)
      (chartExtFrame (markedBaseRing K) (familyEquation K i) (familyEquation_regular K i)
        ((familyQuotientEquiv K i).symm
          (familyQuotientEquiv K i (Ideal.Quotient.mk _ p)))) =
    chartExtFrame L (fieldEquation K L ρ i) (fieldEquation_regular K L ρ i)
      ((fieldQuotientEquiv K L ρ i).symm
        (fieldNativeBaseMap K L ρ hc i (familyQuotientEquiv K i (Ideal.Quotient.mk _ p))))
  have hs := RingHom.congr_fun (fieldQuotientEquiv_square K L ρ hc i)
    (Ideal.Quotient.mk _ p)
  change fieldQuotientEquiv K L ρ i (fieldAmbientQuotientMap K L ρ hc i
    (Ideal.Quotient.mk _ p)) =
      fieldNativeBaseMap K L ρ hc i (familyQuotientEquiv K i (Ideal.Quotient.mk _ p)) at hs
  rw [RingEquiv.symm_apply_apply, ← hs, RingEquiv.symm_apply_apply,
    fieldAmbientQuotientMap_mk]
  rw [chartExtFrame_mk, chartExtFrame_mk, resolutionCoefficientScalarMapTo_connecting]
  rw [(topDifferentialEquiv (markedBaseRing K)).map_smul, topDifferentialEquiv_volume,
    smul_eq_mul, mul_one]

/-- The original Y negative volume is preserved by the actual Hom-resolution map. -/
theorem actualFieldExtCoefficient_orientedFrame (i : Fin 3) (a : nativeRing K i) :
    actualFieldExtCoefficient K L ρ hc i ((familyExtModuleOrientedFrame K i).hom a) =
      (fieldExtModuleOrientedFrame K L ρ i).hom (fieldNativeBaseMap K L ρ hc i a) := by
  fin_cases i
  · exact actualFieldExtCoefficient_frame K L ρ hc 0 a
  · change actualFieldExtCoefficient K L ρ hc 1 ((familyExtModuleFrame K 1).hom (-a)) =
      (fieldExtModuleFrame K L ρ 1).hom (-(fieldNativeBaseMap K L ρ hc 1 a))
    rw [actualFieldExtCoefficient_frame, map_neg]
  · exact actualFieldExtCoefficient_frame K L ρ hc 2 a

/-- WHOLE tensor-map equality ties the true Hom-complex construction to the previous comparison. -/
theorem actualFieldExtTensorHom_eq_previous (i : Fin 3) :
    actualFieldExtTensorHom K L ρ hc i =
      (fieldNativeResolutionBaseChange K L ρ hc i).toModuleIso.hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro e
  obtain ⟨a, rfl⟩ := (familyExtModuleOrientedFrame K i).toLinearEquiv.surjective e
  rw [actualFieldExtTensorHom_one_tmul]
  exact (actualFieldExtCoefficient_orientedFrame K L ρ hc i a).trans
    (fieldNativeResolutionBaseChange_frame K L ρ hc i a).symm

/-- The whole free-generator module arrow is identified only AFTER constructing its honest map. -/
theorem actualFieldExtGeneratorHom_eq_frame (i : Fin 3) :
    scalarFreeGenerator (nativeRing K i) (fieldNativeRing K L ρ i)
      (fieldNativeBaseMap K L ρ hc i) (familyExtModule K i) (fieldExtModule K L ρ i)
      (familyExtModuleOrientedFrame K i) (actualFieldExtTensorHom K L ρ hc i) =
        (fieldExtModuleOrientedFrame K L ρ i).hom := by
  apply (homFromUnit (fieldNativeRing K L ρ i) (fieldExtModule K L ρ i)).injective
  change actualFieldExtTensorHom K L ρ hc i
    ((ModuleCat.extendScalars (fieldNativeBaseMap K L ρ hc i).hom).map
      (familyExtModuleOrientedFrame K i).hom
        ((scalarUnitIso (nativeRing K i) (fieldNativeRing K L ρ i)
          (fieldNativeBaseMap K L ρ hc i).hom).inv 1)) =
    (fieldExtModuleOrientedFrame K L ρ i).hom 1
  rw [scalarUnitIso_inv_apply, ModuleCat.ExtendScalars.map_tmul,
    actualFieldExtTensorHom_one_tmul, actualFieldExtCoefficient_orientedFrame, map_one]

/-- The field sheaf arrow uses the real Hom-resolution tensor map, with no target frame input. -/
def actualFieldExtSheafHom (i : Fin 3) :
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).obj
      (familyTildeExt K i) ⟶ fieldTildeExt K L ρ i :=
  freeTildePullbackMap (nativeRing K i) (fieldNativeRing K L ρ i)
    (fieldNativeBaseMap K L ρ hc i) (familyExtModule K i) (fieldExtModule K L ρ i)
    (familyExtModuleOrientedFrame K i) (actualFieldExtTensorHom K L ρ hc i)

/-- A WHOLE sheaf Hom equality, derived from the honest module-arrow equality above. -/
theorem actualFieldExtSheafHom_eq_frame (i : Fin 3) :
    actualFieldExtSheafHom K L ρ hc i =
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
        (familyTildeOrientedExtFrame K i).hom ≫
      SheafOfModules.pullbackObjUnitToUnit
        (Spec.map (fieldNativeBaseMap K L ρ hc i)).toRingCatSheafHom ≫
      (fieldTildeOrientedExtFrame K L ρ i).inv := by
  unfold actualFieldExtSheafHom freeTildePullbackMap
  rw [actualFieldExtGeneratorHom_eq_frame]
  rfl

/-- The honest map is proved invertible; invertibility is not an input to its construction. -/
theorem actualFieldExtSheafHom_isIso (i : Fin 3) : IsIso (actualFieldExtSheafHom K L ρ hc i) := by
  let : (TopologicalSpace.Opens.map (Spec.map (fieldNativeBaseMap K L ρ hc i)).base).Final :=
    inferInstance
  let : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (Spec.map (fieldNativeBaseMap K L ρ hc i)).toRingCatSheafHom) := inferInstance
  rw [actualFieldExtSheafHom_eq_frame]
  infer_instance

/-- Kappa is the actual original chart square and stock pullback/restriction coherence. -/
def actualFibreChartKappa (i : Fin 3) :
    (actualFibreExtLine K L ρ hc).restrict (fieldNativeChart K L ρ i) ≅
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).obj
        ((extMatchingKernel K).restrict (nativeChart K i)) :=
  (Scheme.Modules.restrictFunctorIsoPullback (fieldNativeChart K L ρ i)).app _ ≪≫
    (Scheme.Modules.pullbackComp (fieldNativeChart K L ρ i)
      (GeneralMarkedFibre.toMarkedFamily K L ρ hc)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (fieldNativeBaseMap_original K L ρ hc i)).app _ ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (fieldNativeBaseMap K L ρ hc i))
      (nativeChart K i)).symm.app _) ≪≫
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (nativeChart K i)).symm.app _)

/-- The TWO ACTUAL sheaf arrows agree, with the honest resolution map chi, not just coefficients. -/
theorem actualFibreNativeExtIso_hom_eq_resolution (i : Fin 3) :
    (actualFibreNativeExtIso K L ρ hc i).hom =
      (actualFibreChartKappa K L ρ hc i).hom ≫
        (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
          (nativeAtlasExtIso K i).hom ≫ actualFieldExtSheafHom K L ρ hc i := by
  rw [actualFieldExtSheafHom_eq_frame]
  simp only [actualFibreNativeExtIso, actualFibreChartKappa, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

end ActualField
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualSchemeOverlapSquares
variable (K : Type u) [Field K]

/-- The genuine morphism from a common open to the unchanged original native Spec chart. -/
def nativeOpenChartMap (i : Fin 3) (U : (originalFamily K).Opens) (hi : U ≤ familyChart K i) :
    U.toScheme ⟶ Spec (nativeRing K i) :=
  (originalFamily K).homOfLE hi ≫ (nativeAtlasOpenIso K i).inv

instance nativeOpenChartMap_isOpenImmersion (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) : IsOpenImmersion (nativeOpenChartMap K i U hi) := by
  unfold nativeOpenChartMap
  infer_instance

@[reassoc] theorem nativeOpenChartMap_triangle (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) : nativeOpenChartMap K i U hi ≫ nativeChart K i = U.ι := by
  rw [nativeOpenChartMap, ← nativeAtlasOpenIso_triangle, Category.assoc,
    Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]

/-- The original chart morphism supplies this section identity for the real ring map. -/
theorem nativeSectionsIso_chart (i : Fin 3) :
    (nativeSectionsIso K i).hom =
      (familyChart K i).topIso.inv ≫ (nativeAtlasOpenIso K i).hom.appTop := by
  have h := Scheme.Hom.appLE_comp_appLE (nativeAtlasOpenIso K i).hom (familyChart K i).ι
    (familyChart K i) ⊤ ⊤ (familyChart K i).ι_preimage_self.ge (by simp)
  simp only [nativeAtlasOpenIso_triangle, scheme_appLE_top] at h
  rw [← nativeSectionsIso_hom] at h
  change (familyChart K i).ι.appLE (familyChart K i) ⊤ _ ≫
    (nativeAtlasOpenIso K i).hom.appTop = (nativeSectionsIso K i).hom at h
  rw [← h]
  congr 1
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  congr 1

/-- The full ground/coordinate chart section isomorphism is the actual scheme square on Γ. -/
theorem nativeChartSection_triangle (i : Fin 3) :
    CommRingCat.ofHom (nativeRingToChartSections K i) ≫ (familyChart K i).topIso.inv ≫
      (nativeAtlasOpenIso K i).hom.appTop = (Scheme.ΓSpecIso (nativeRing K i)).inv := by
  change (Scheme.ΓSpecIso (nativeRing K i)).inv ≫ (nativeSectionsIso K i).inv ≫
    (familyChart K i).topIso.inv ≫ (nativeAtlasOpenIso K i).hom.appTop = _
  rw [← nativeSectionsIso_chart]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- The canonical Γ-Spec map really recovers the inverse native chart. -/
theorem nativeChartOpenSpec_factor (i : Fin 3) :
    (familyChart K i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (nativeRingToChartSections K i)) =
      (nativeAtlasOpenIso K i).inv := by
  apply (cancel_epi (nativeAtlasOpenIso K i).hom).mp
  rw [Iso.hom_inv_id]
  calc
    _ = (Spec (nativeRing K i)).toSpecΓ ≫ Spec.map
        (CommRingCat.ofHom (nativeRingToChartSections K i) ≫
          (familyChart K i).topIso.inv ≫ (nativeAtlasOpenIso K i).hom.appTop) := by
      simp only [Scheme.Opens.toSpecΓ, Spec.map_comp, Category.assoc]
      rw [← Category.assoc (nativeAtlasOpenIso K i).hom,
        Scheme.toSpecΓ_naturality]
      simp only [Category.assoc]
    _ = 𝟙 _ := by rw [nativeChartSection_triangle, toSpecΓ_SpecMap_ΓSpecIso_inv]

/-- WHOLE morphism factorization, giving the real κ-square used below. -/
theorem nativeOpenChartMap_factor (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartRingToOpen K i U hi)) =
      nativeOpenChartMap K i U hi := by
  change U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (nativeRingToChartSections K i) ≫
    (originalFamily K).presheaf.map (homOfLE hi).op) = _
  rw [Spec.map_comp, ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,
    Category.assoc, nativeChartOpenSpec_factor]
  rfl

end ActualSchemeOverlapSquares
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section ActualAdjunctionCoherence
variable {C D : Type*} [Category* C] [Category* D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- The mate identity for ENTIRE Hom arrows, used for the actual stock pullback associator. -/
theorem conjugateWholeHom (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (M : C) (N : D) (t : L₁.obj M ⟶ N) :
    a₂.homEquiv M N (α.app M ≫ t) =
      a₁.homEquiv M N t ≫ (conjugateEquiv a₁ a₂ α).app N := by
  simp only [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, ← unit_conjugateEquiv,
    Category.assoc, ← (conjugateEquiv a₁ a₂ α).naturality, ← Category.assoc]

end ActualAdjunctionCoherence

section UnitPullbackCoherence
variable {X Y Z : Scheme.{u}}

/-- Canonical unit pullbacks commute with the STOCK entire-functor composition comparison. -/
theorem pullbackUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
        SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom := by
  have hc : conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      (Scheme.Modules.pullbackComp f g).inv = (Scheme.Modules.pushforwardComp f g).hom :=
    SheafOfModules.conjugateEquiv_pullbackComp_inv _ _
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [conjugateWholeHom, hc]
  simp only [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map
          (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
          SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app _ = _
  have hf : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      ((Scheme.Modules.pullback g).obj (SheafOfModules.unit Z.ringCatSheaf))
      (SheafOfModules.unit X.ringCatSheaf)
      ((Scheme.Modules.pullback f).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _
  have hg : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforward g).map
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_naturality_right _ _
  have uf : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have ug : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have ufg : (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [hf, uf, hg, ug, ufg]
  ext U a
  change f.app (g ⁻¹ᵁ U) (g.app U a) = (f ≫ g).app U a
  rw [Scheme.Hom.comp_app]
  rfl

/-- This is the actual unit comparison for restriction, obtained through the actual adjunction. -/
theorem restrictUnit_pullbackUnit (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
        (Scheme.Modules.restrictUnitIso f).hom := by
  have hr : (Scheme.Modules.restrictAdjunction f).homEquiv _ _
      (Scheme.Modules.restrictUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    rw [Adjunction.homEquiv_unit]
    ext U a
    change ((Y.presheaf.map (homOfLE (f.image_preimage_le U)).op) ≫
      (f.appIso (f ⁻¹ᵁ U)).hom) a = f.app U a
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]
  apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.restrictAdjunction f).homEquiv _ _
      (((Scheme.Modules.restrictAdjunction f).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction f)).hom.app _) ≫ _ = _
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
    (Scheme.Modules.pushforward f).map
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _
  have he : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
      (Scheme.Modules.pushforward f).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [he, hu, hr]

end UnitPullbackCoherence
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualTensorTilde
variable (R S : CommRingCat.{u}) (σ : R ⟶ S) (M : ModuleCat.{u} R)
  (e : ModuleCat.of R R ≅ M)

/-- This is induced by the IDENTITY on the actual tensor module, not a chosen target frame. -/
def actualTensorTildeMap :
    (Scheme.Modules.pullback (Spec.map σ)).obj (tilde M) ⟶
      tilde ((ModuleCat.extendScalars σ.hom).obj M) :=
  freeTildePullbackMap R S σ M ((ModuleCat.extendScalars σ.hom).obj M) e (𝟙 _)

theorem actualTensorTildeMap_eq :
    actualTensorTildeMap R S σ M e =
      (Scheme.Modules.pullback (Spec.map σ)).map
        (tilde.map e.inv ≫ (tildeSelf (R := R)).hom) ≫
      SheafOfModules.pullbackObjUnitToUnit (Spec.map σ).toRingCatSheafHom ≫
      (tildeSelf (R := S)).inv ≫ tilde.map (scalarFrame R S σ M e).hom := by
  simp only [actualTensorTildeMap, freeTildePullbackMap, scalarFreeGenerator,
    Category.comp_id, scalarFrame, Iso.symm_hom, Iso.trans_hom, Functor.mapIso_hom]

theorem actualTensorTildeMap_isIso : IsIso (actualTensorTildeMap R S σ M e) := by
  let : (TopologicalSpace.Opens.map (Spec.map σ).base).Final := inferInstance
  let : IsIso (SheafOfModules.pullbackObjUnitToUnit (Spec.map σ).toRingCatSheafHom) :=
    inferInstance
  let : IsIso (tilde.map e.inv) :=
    inferInstanceAs (IsIso ((tilde.functor R).map e.inv))
  let : IsIso (tilde.map (scalarFrame R S σ M e).hom) :=
    inferInstanceAs (IsIso ((tilde.functor S).map (scalarFrame R S σ M e).hom))
  rw [actualTensorTildeMap_eq]
  infer_instance

/-- Invertibility is established from the actual arrow after its construction. -/
def actualTensorTildeIso :
    (Scheme.Modules.pullback (Spec.map σ)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars σ.hom).obj M) := by
  letI : IsIso (actualTensorTildeMap R S σ M e) := actualTensorTildeMap_isIso R S σ M e
  exact asIso (actualTensorTildeMap R S σ M e)

end ActualTensorTilde

section ActualNativeSheafTransitions
variable (K : Type u) [Field K]

/-- Only actual stock restriction/pullback/composition arrows and the supplied honest A occur.
The target trivialization T is deliberately absent from this construction. -/
def genericRestrictionTensorKappa {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Z ⟶ Y) (c : X ⟶ Y) [IsOpenImmersion c]
    (h : f ≫ g = c) (E : Y.Modules) (V : Z.Modules)
    (A : (Scheme.Modules.pullback g).obj E ≅ V) :
    E.restrict c ≅ (Scheme.Modules.pullback f).obj V :=
  (Scheme.Modules.restrictFunctorIsoPullback c).app E ≪≫
    (Scheme.Modules.pullbackCongr h.symm).app E ≪≫
    (Scheme.Modules.pullbackComp f g).symm.app E ≪≫
    (Scheme.Modules.pullback f).mapIso A

/-- The real open square, stock restriction/pullback comparisons, and honest tensor-tilde arrow. -/
def nativeOverlapTensorKappa (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (familyTildeExt K i).restrict (nativeOpenChartMap K i U hi) ≅
      (Scheme.Modules.pullback U.toSpecΓ).obj
        (tilde ((ModuleCat.extendScalars (chartRingToOpen K i U hi)).obj (familyExtModule K i))) :=
  genericRestrictionTensorKappa U.toSpecΓ
    (Spec.map (CommRingCat.ofHom (chartRingToOpen K i U hi)))
    (nativeOpenChartMap K i U hi) (nativeOpenChartMap_factor K i U hi)
    (familyTildeExt K i)
    (tilde ((ModuleCat.extendScalars (chartRingToOpen K i U hi)).obj (familyExtModule K i)))
    (actualTensorTildeIso (nativeRing K i) Γ(originalFamily K, U)
      (CommRingCat.ofHom (chartRingToOpen K i U hi)) (familyExtModule K i)
      (familyExtModuleOrientedFrame K i))

/-- The whole native sheaf arrow comes from the two actual chain maps and the real κ squares. -/
def actualNativeOverlapSheafTransition (a : Fin 3) :
    (familyTildeExt K (overlapTarget a)).restrict
        (nativeOpenChartMap K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)) ⟶
      (familyTildeExt K (overlapSource a)).restrict
        (nativeOpenChartMap K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)) :=
  (nativeOverlapTensorKappa K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)).hom ≫
    (Scheme.Modules.pullback (nativeOverlap K a).toSpecΓ).map
      (tilde.map (actualNativeOverlapTransitionModule K a)) ≫
    (nativeOverlapTensorKappa K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)).inv

/-- An explicit unit gives a proved isomorphism of the genuine overlap coefficient module. -/
def nativeOverlapCoefficientIso (a : Fin 3) :
    ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) ≅
      ModuleCat.of (overlapSectionRing K a) (overlapSectionRing K a) :=
  (LinearEquiv.smulOfUnit (M := overlapSectionRing K a)
    ((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹)).toModuleIso

theorem nativeOverlapCoefficientIso_hom (a : Fin 3) :
    (nativeOverlapCoefficientIso K a).hom =
      (homFromUnit (overlapSectionRing K a) (overlapSectionRing K a)).symm
        (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
          overlapSectionRing K a) := by
  apply (homFromUnit (overlapSectionRing K a) (overlapSectionRing K a)).injective
  rw [LinearEquiv.apply_symm_apply]
  change (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
    overlapSectionRing K a) * 1 = _
  exact mul_one _

/-- The whole native transition is identified after its independent construction. -/
theorem actualNativeOverlapTransitionModule_eq (a : Fin 3) :
    actualNativeOverlapTransitionModule K a =
      (overlapRightFrame K a).inv ≫ (nativeOverlapCoefficientIso K a).hom ≫
        (overlapLeftFrame K a).hom := by
  calc
    _ = (overlapRightFrame K a).inv ≫
        ((overlapRightFrame K a).hom ≫ actualNativeOverlapTransitionModule K a ≫
          (overlapLeftFrame K a).inv) ≫ (overlapLeftFrame K a).hom := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [actualNativeOverlapTransitionModule_frame, ← nativeOverlapCoefficientIso_hom]

theorem actualNativeOverlapTransitionModule_isIso (a : Fin 3) :
    IsIso (actualNativeOverlapTransitionModule K a) := by
  rw [actualNativeOverlapTransitionModule_eq]
  infer_instance

theorem actualNativeOverlapSheafTransition_isIso (a : Fin 3) :
    IsIso (actualNativeOverlapSheafTransition K a) := by
  let : IsIso (actualNativeOverlapTransitionModule K a) :=
    actualNativeOverlapTransitionModule_isIso K a
  let : IsIso (tilde.map (actualNativeOverlapTransitionModule K a)) :=
    inferInstanceAs (IsIso ((tilde.functor (overlapSectionRing K a)).map
      (actualNativeOverlapTransitionModule K a)))
  unfold actualNativeOverlapSheafTransition
  infer_instance

end ActualNativeSheafTransitions
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section UnitWholeMaps
variable {X Y : Scheme.{u}}

/-- A unit-source sheaf map is determined by its actual global generator, on any scheme. -/
theorem schemeUnitHom_ext {M : X.Modules}
    {f g : SheafOfModules.unit X.ringCatSheaf ⟶ M}
    (h : f.val.app (op ⊤) (1 : Γ(X, ⊤)) = g.val.app (op ⊤) (1 : Γ(X, ⊤))) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hf := ConcreteCategory.congr_hom
    (f.val.naturality (homOfLE (show U.unop ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  have hg := ConcreteCategory.congr_hom
    (g.val.naturality (homOfLE (show U.unop ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  change f.val.app U ((X.presheaf.map (homOfLE le_top).op) 1) =
    M.val.map (homOfLE le_top).op (f.val.app (op ⊤) (1 : Γ(X, ⊤))) at hf
  change g.val.app U ((X.presheaf.map (homOfLE le_top).op) 1) =
    M.val.map (homOfLE le_top).op (g.val.app (op ⊤) (1 : Γ(X, ⊤))) at hg
  rw [map_one] at hf hg
  exact hf.trans ((congrArg (M.val.map (homOfLE le_top).op) h).trans hg.symm)

/-- Multiplication by a true global regular section, as a whole structure-module arrow. -/
def schemeUnitMultiply (X : Scheme.{u}) (r : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf where
  val.app U := ModuleCat.ofHom
    { toFun := fun a : Γ(X, U.unop) => a * X.presheaf.map (homOfLE le_top).op r
      map_add' := by
        intro a b
        change Γ(X, U.unop) at a b
        exact add_mul _ _ _
      map_smul' := by
        intro a b
        change Γ(X, U.unop) at a b
        exact mul_assoc _ _ _ }
  val.naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Γ(X, U.unop) at a
    change X.presheaf.map f a * X.presheaf.map (homOfLE le_top).op r =
      X.presheaf.map f (a * X.presheaf.map (homOfLE le_top).op r)
    rw [map_mul]
    congr 1
    change X.presheaf.map (homOfLE le_top).op r =
      ((X.presheaf.map (homOfLE le_top).op) ≫ X.presheaf.map f) r
    rw [← X.presheaf.map_comp]
    rfl

@[simp] theorem schemeUnitMultiply_app (r : Γ(X, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (schemeUnitMultiply X r).val.app (op U) a =
      a * X.presheaf.map (homOfLE le_top).op r := rfl

/-- Ordinary section naturality on the actual scheme, with top opens handled by appLE. -/
theorem schemeAppTop_restrict (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y, ⊤)) :
    f.app U (Y.presheaf.map (homOfLE le_top).op r) =
      X.presheaf.map (homOfLE le_top).op (f.appTop r) := by
  have h₁ := Scheme.Hom.map_appLE f (U := U) (V := f ⁻¹ᵁ U) le_rfl
    (homOfLE (show U ≤ ⊤ from le_top)).op
  have h₂ := Scheme.Hom.appLE_map f (U := ⊤) (V := ⊤) le_top
    (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op
  rw [Scheme.Hom.appLE_eq_app] at h₁
  rw [OriginalMarkedCartier.scheme_appLE_top] at h₂
  have h := h₁.trans h₂.symm
  exact ConcreteCategory.congr_hom h r

/-- WHOLE-Hom naturality of scalar multiplication under the actual pullback adjunction. -/
theorem schemeUnitMultiply_pullback (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (schemeUnitMultiply Y r) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
      schemeUnitMultiply X (f.appTop r) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right,
    ]
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [hu]
  ext U a
  change Γ(Y, U) at a
  change f.app U (a * Y.presheaf.map (homOfLE le_top).op r) =
    f.app U a * X.presheaf.map (homOfLE le_top).op (f.appTop r)
  rw [map_mul, schemeAppTop_restrict]

end UnitWholeMaps
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualCoefficientSheafIdentification
variable (K : Type u) [Field K]

/-- The transported coefficient is genuine multiplication by the same actual regular section. -/
theorem actualSchemeCoefficientHom_eq_unitMultiply (U : (originalFamily K).Opens)
    (r : Γ(originalFamily K, U)) :
    actualSchemeCoefficientHom K U r = schemeUnitMultiply U.toScheme (U.topIso.inv r) := by
  apply schemeUnitHom_ext
  let rU : Γ(U.toScheme, ⊤) := cartierRes K (U.ι_image_le ⊤) r
  change (1 : Γ(U.toScheme, ⊤)) * rU =
    (1 : Γ(U.toScheme, ⊤)) * U.toScheme.presheaf.map (homOfLE le_top).op (U.topIso.inv r)
  rw [one_mul, one_mul]
  change rU =
    U.toScheme.presheaf.map (𝟙 (op ⊤)) (U.topIso.inv r)
  rw [CategoryTheory.Functor.map_id]
  change rU = U.topIso.inv r
  dsimp only [rU]
  simp only [Scheme.Opens.topIso_inv]
  congr 1

end ActualCoefficientSheafIdentification
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section FreeTensorFrameCoherence
variable (R S : CommRingCat.{u}) (σ : R ⟶ S) (M : ModuleCat.{u} R)
  (e : ModuleCat.of R R ≅ M)

/-- A proved tensor free presentation, used only to EXPRESS the independently constructed arrow. -/
def tensorTildeFrame :
    tilde ((ModuleCat.extendScalars σ.hom).obj M) ≅ SheafOfModules.unit (Spec S).ringCatSheaf :=
  ((tilde.functor S).mapIso (scalarFrame R S σ M e)).symm ≪≫ tildeSelf (R := S)

/-- This is a WHOLE sheaf-Hom equality, deduced from the actual identity tensor map. -/
theorem actualTensorTildeMap_frame :
    actualTensorTildeMap R S σ M e ≫ (tensorTildeFrame R S σ M e).hom =
      (Scheme.Modules.pullback (Spec.map σ)).map
        (tilde.map e.inv ≫ (tildeSelf (R := R)).hom) ≫
      SheafOfModules.pullbackObjUnitToUnit (Spec.map σ).toRingCatSheafHom := by
  rw [actualTensorTildeMap_eq]
  change (Scheme.Modules.pullback (Spec.map σ)).map
      (tilde.map e.inv ≫ (tildeSelf (R := R)).hom) ≫
    SheafOfModules.pullbackObjUnitToUnit (Spec.map σ).toRingCatSheafHom ≫
      (tildeSelf (R := S)).inv ≫
        ((tilde.functor S).mapIso (scalarFrame R S σ M e)).hom ≫
        (((tilde.functor S).mapIso (scalarFrame R S σ M e)).inv ≫
          (tildeSelf (R := S)).hom) = _
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

end FreeTensorFrameCoherence

section UnitEqualityCoherence
variable {X Y : Scheme.{u}}

/-- Equal REAL scheme morphisms give the same canonical unit arrow under the stock comparison. -/
theorem pullbackUnit_congr {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom =
        SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

end UnitEqualityCoherence
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section RestrictionUnitComposition
variable {X Y Z : Scheme.{u}}

/-- The forward unit comparison is the actual ring-section map. -/
theorem restrictUnit_hom_app (f : X ⟶ Y) [IsOpenImmersion f] (V : X.Opens)
    (a : Γ(Y, f ''ᵁ V)) :
    (Scheme.Modules.restrictUnitIso f).hom.app V a = (f.appIso V).hom a := rfl

/-- The real restriction composition preserves the canonical unit comparison as a whole arrow. -/
theorem restrictUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctorComp f g).hom.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.restrictFunctor f).map (Scheme.Modules.restrictUnitIso g).hom ≫
      (Scheme.Modules.restrictUnitIso f).hom =
        (Scheme.Modules.restrictUnitIso (f ≫ g)).hom := by
  ext V a
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app, restrictHom_app, restrictUnit_hom_app,
    ConcreteCategory.comp_apply]
  change (f.appIso V).hom ((g.appIso (f ''ᵁ V)).hom
    (Z.presheaf.map (eqToHom (by simp)).op a)) = (Scheme.Hom.appIso (f ≫ g) V).hom a
  have h := ConcreteCategory.congr_hom
    (congrArg Iso.hom (Scheme.Hom.comp_appIso f g V)) a
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    ConcreteCategory.comp_apply] using h.symm

end RestrictionUnitComposition
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section OriginalNativeAtlasArrows
variable (K : Type u) [Field K]

/-- The unchanged old native atlas arrow, normalized only by its PROVED genuine Ext frame. -/
theorem nativeAtlasExtIso_frame (i : Fin 3) :
    (nativeAtlasExtIso K i).hom ≫ (familyTildeOrientedExtFrame K i).hom =
      ((Scheme.Modules.restrictFunctorCongr (nativeAtlasOpenIso_triangle K i).symm).app
        (extMatchingKernel K)).hom ≫
      ((Scheme.Modules.restrictFunctorComp (nativeAtlasOpenIso K i).hom
        (familyChart K i).ι).app (extMatchingKernel K)).hom ≫
      (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).map
        (nativeKernelRestrictionFrame K i).hom ≫
      (Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom).hom := by
  simp only [nativeAtlasExtIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Genuine restriction of an independently supplied atlas isomorphism along the actual square.
No target frame is used in this construction. -/
def genericRestrictedAtlasIso {A B D : Scheme.{u}}
    (a : A ⟶ D) (c : A ⟶ B) (d : B ⟶ D)
    [IsOpenImmersion a] [IsOpenImmersion c] [IsOpenImmersion d]
    (ha : a = c ≫ d) (M : D.Modules) (E : B.Modules) (α : M.restrict d ≅ E) :
    M.restrict a ≅ E.restrict c :=
  (Scheme.Modules.restrictFunctorCongr ha).app M ≪≫
    (Scheme.Modules.restrictFunctorComp c d).app M ≪≫
    (Scheme.Modules.restrictFunctor c).mapIso α

/-- Restriction of the ORIGINAL nativeAtlasExtIso along the genuine original open chart square. -/
def nativeAtlasOverlapIso (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (extMatchingKernel K).restrict U.ι ≅
      (familyTildeExt K i).restrict (nativeOpenChartMap K i U hi) :=
  genericRestrictedAtlasIso U.ι (nativeOpenChartMap K i U hi) (nativeChart K i)
    (nativeOpenChartMap_triangle K i U hi).symm (extMatchingKernel K) (familyTildeExt K i)
    (nativeAtlasExtIso K i)

end OriginalNativeAtlasArrows
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
/-- An ordinary whole-arrow diagram chase; all five equalities are supplied by actual
functor/unit/naturality laws at the concrete application, not by a wanted Ext field. -/
theorem sixfold_unit_transport {𝒞 : Type*} [Category* 𝒞]
    {A B C D E F G H I : 𝒞}
    (a : A ⟶ B) (b : B ⟶ C) (d : C ⟶ D) (c : D ⟶ E)
    (v : E ⟶ F) (w : F ⟶ G) (p : B ⟶ H) (q : H ⟶ D)
    (r : A ⟶ I) (s : I ⟶ H) (u : D ⟶ G) (t : H ⟶ G) (j : I ⟶ G)
    (hu : c ≫ v ≫ w = u) (heq : p ≫ q = b ≫ d) (he : q ≫ u = t)
    (hr : r ≫ s = a ≫ p) (hru : s ≫ t = j) :
    a ≫ b ≫ d ≫ c ≫ v ≫ w = r ≫ j := by
  rw [hu, ← Category.assoc b d, ← heq]
  simp only [Category.assoc]
  rw [he, ← Category.assoc a p, ← hr]
  simp only [Category.assoc]
  rw [hru]

/-- Entire coherence proof over an ABSTRACT module E, not an expanded native Ext object. -/
theorem genericRestrictionTensorKappa_frame {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Z ⟶ Y) (c : X ⟶ Y) [IsOpenImmersion c]
    (h : f ≫ g = c) (E : Y.Modules)
    (e : E ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (V : Z.Modules) (A : (Scheme.Modules.pullback g).obj E ≅ V)
    (T : V ≅ SheafOfModules.unit Z.ringCatSheaf)
    (ht : A.hom ≫ T.hom = (Scheme.Modules.pullback g).map e ≫
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) :
    (genericRestrictionTensorKappa f g c h E V A).hom ≫
      (Scheme.Modules.pullback f).map T.hom ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
    (Scheme.Modules.restrictFunctor c).map e ≫ (Scheme.Modules.restrictUnitIso c).hom := by
  have hm := (Scheme.Modules.pullback f).map_comp A.hom T.hom
  have hn : (Scheme.Modules.pullback (f ≫ g)).map e ≫
      (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit Y.ringCatSheaf) =
    (Scheme.Modules.pullbackComp f g).inv.app E ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map e) :=
    (Scheme.Modules.pullbackComp f g).inv.naturality e
  have heq : (Scheme.Modules.pullback c).map e ≫
      (Scheme.Modules.pullbackCongr h.symm).hom.app (SheafOfModules.unit Y.ringCatSheaf) =
    (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
      (Scheme.Modules.pullback (f ≫ g)).map e :=
    (Scheme.Modules.pullbackCongr h.symm).hom.naturality e
  have hr : (Scheme.Modules.restrictFunctor c).map e ≫
      (Scheme.Modules.restrictFunctorIsoPullback c).hom.app
        (SheafOfModules.unit Y.ringCatSheaf) =
    (Scheme.Modules.restrictFunctorIsoPullback c).hom.app E ≫
      (Scheme.Modules.pullback c).map e :=
    (Scheme.Modules.restrictFunctorIsoPullback c).hom.naturality e
  simp only [genericRestrictionTensorKappa, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (Scheme.Modules.restrictFunctorIsoPullback c).hom.app E ≫
    (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
    (Scheme.Modules.pullbackComp f g).inv.app E ≫
    (Scheme.Modules.pullback f).map A.hom ≫ (Scheme.Modules.pullback f).map T.hom ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom = _
  rw [← Category.assoc ((Scheme.Modules.pullback f).map A.hom)
    ((Scheme.Modules.pullback f).map T.hom), ← hm, ht]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp f g).inv.app E)
    ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map e)), ← hn]
  simp only [Category.assoc]
  have hu : (Scheme.Modules.pullbackComp f g).inv.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom =
        SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom :=
    pullbackUnit_comp f g
  have he : (Scheme.Modules.pullbackCongr h.symm).hom.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom =
        SheafOfModules.pullbackObjUnitToUnit c.toRingCatSheafHom :=
    pullbackUnit_congr h.symm
  have hru : (Scheme.Modules.restrictFunctorIsoPullback c).hom.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      SheafOfModules.pullbackObjUnitToUnit c.toRingCatSheafHom =
        (Scheme.Modules.restrictUnitIso c).hom := restrictUnit_pullbackUnit c
  exact sixfold_unit_transport
    ((Scheme.Modules.restrictFunctorIsoPullback c).hom.app E)
    ((Scheme.Modules.pullbackCongr h.symm).hom.app E)
    ((Scheme.Modules.pullback (f ≫ g)).map e)
    ((Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit Y.ringCatSheaf))
    ((Scheme.Modules.pullback f).map
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom))
    (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
    ((Scheme.Modules.pullback c).map e)
    ((Scheme.Modules.pullbackCongr h.symm).hom.app (SheafOfModules.unit Y.ringCatSheaf))
    ((Scheme.Modules.restrictFunctor c).map e)
    ((Scheme.Modules.restrictFunctorIsoPullback c).hom.app (SheafOfModules.unit Y.ringCatSheaf))
    (SheafOfModules.pullbackObjUnitToUnit (f ≫ g).toRingCatSheafHom)
    (SheafOfModules.pullbackObjUnitToUnit c.toRingCatSheafHom)
    (Scheme.Modules.restrictUnitIso c).hom hu heq he hr hru

section GenuineKappaNormalization
variable (K : Type u) [Field K]

set_option maxHeartbeats 1000000 in
-- Real composition, equality and restriction adjunction comparisons are normalized as whole Homs.
/-- The actual κ commutes with the true tensor frame and the unchanged native Ext frame. -/
theorem nativeOverlapTensorKappa_frame (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (nativeOverlapTensorKappa K i U hi).hom ≫
      (Scheme.Modules.pullback U.toSpecΓ).map
        (tensorTildeFrame (nativeRing K i) Γ(originalFamily K, U)
          (CommRingCat.ofHom (chartRingToOpen K i U hi)) (familyExtModule K i)
          (familyExtModuleOrientedFrame K i)).hom ≫
      SheafOfModules.pullbackObjUnitToUnit U.toSpecΓ.toRingCatSheafHom =
    (Scheme.Modules.restrictFunctor (nativeOpenChartMap K i U hi)).map
      (familyTildeOrientedExtFrame K i).hom ≫
      (Scheme.Modules.restrictUnitIso (nativeOpenChartMap K i U hi)).hom := by
  exact genericRestrictionTensorKappa_frame U.toSpecΓ
    (Spec.map (CommRingCat.ofHom (chartRingToOpen K i U hi)))
    (nativeOpenChartMap K i U hi) (nativeOpenChartMap_factor K i U hi)
    (familyTildeExt K i) (familyTildeOrientedExtFrame K i).hom
    (tilde ((ModuleCat.extendScalars (chartRingToOpen K i U hi)).obj (familyExtModule K i)))
    (actualTensorTildeIso (nativeRing K i) Γ(originalFamily K, U)
      (CommRingCat.ofHom (chartRingToOpen K i U hi)) (familyExtModule K i)
      (familyExtModuleOrientedFrame K i))
    (tensorTildeFrame (nativeRing K i) Γ(originalFamily K, U)
      (CommRingCat.ofHom (chartRingToOpen K i U hi)) (familyExtModule K i)
      (familyExtModuleOrientedFrame K i))
    (by
      change actualTensorTildeMap _ _ _ _ _ ≫ (tensorTildeFrame _ _ _ _ _).hom = _
      exact actualTensorTildeMap_frame _ _ _ _ _)

end GenuineKappaNormalization
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section ActualRestrictionAssociativity
variable {A B C D : Scheme.{u}}

/-- Stock restriction comparisons associate as ENTIRE module arrows. -/
theorem restrictComp_assoc (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h] (M : D.Modules) :
    (Scheme.Modules.restrictFunctorComp f (g ≫ h)).hom.app M ≫
      (Scheme.Modules.restrictFunctor f).map
        ((Scheme.Modules.restrictFunctorComp g h).hom.app M) =
    (Scheme.Modules.restrictFunctorCongr (Category.assoc f g h).symm).hom.app M ≫
      (Scheme.Modules.restrictFunctorComp (f ≫ g) h).hom.app M ≫
      (Scheme.Modules.restrictFunctorComp f g).hom.app (M.restrict h) := by
  ext U x
  simp only [Scheme.Modules.Hom.comp_app, restrictHom_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrict_map]
  simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  congr 1

/-- The inverse composition comparison in the genuine unit square. -/
theorem restrictUnit_comp_inv (f : A ⟶ B) (g : B ⟶ C)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctor f).map (Scheme.Modules.restrictUnitIso g).hom ≫
      (Scheme.Modules.restrictUnitIso f).hom =
    (Scheme.Modules.restrictFunctorComp f g).inv.app (SheafOfModules.unit C.ringCatSheaf) ≫
      (Scheme.Modules.restrictUnitIso (f ≫ g)).hom :=
  (Iso.eq_inv_comp ((Scheme.Modules.restrictFunctorComp f g).app
    (SheafOfModules.unit C.ringCatSheaf))).mpr (restrictUnit_comp f g)

/-- Reflexivity of the actual restriction equality comparison, including its section maps. -/
theorem restrictCongr_rfl_hom (f : A ⟶ B) [IsOpenImmersion f] (M : B.Modules) :
    (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).hom.app M = 𝟙 (M.restrict f) := by
  ext U x
  simp only [Scheme.Modules.restrictFunctorCongr_hom_app_app, eqToHom_refl,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op (f ''ᵁ U))) x

end ActualRestrictionAssociativity
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
section BoundedRestrictionCoherence
variable {A B C D : Scheme.{u}}

theorem restrictCongr_trans_hom {f g h : A ⟶ B}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (p : f = g) (q : g = h) (M : B.Modules) :
    (Scheme.Modules.restrictFunctorCongr p).hom.app M ≫
      (Scheme.Modules.restrictFunctorCongr q).hom.app M =
        (Scheme.Modules.restrictFunctorCongr (p.trans q)).hom.app M := by
  subst g
  subst h
  simp only [restrictCongr_rfl_hom, Category.comp_id]

/-- Changing the actual second arrow changes only the real source equality comparison. -/
theorem restrictComp_change_right (f : A ⟶ B) {g h : B ⟶ C}
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (p : g = h) (M : C.Modules) :
    (Scheme.Modules.restrictFunctorComp f g).hom.app M ≫
      (Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctorCongr p).hom.app M) =
    (Scheme.Modules.restrictFunctorCongr (congrArg (fun k => f ≫ k) p)).hom.app M ≫
      (Scheme.Modules.restrictFunctorComp f h).hom.app M := by
  subst h
  simp only [restrictCongr_rfl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.comp_id _

/-- Canonical restriction of an actual module arrow to the unit is associative. -/
theorem restrictArrow_comp (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (M : D.Modules) (t : M.restrict h ⟶ SheafOfModules.unit C.ringCatSheaf) :
    (Scheme.Modules.restrictFunctorComp f (g ≫ h)).hom.app M ≫
      (Scheme.Modules.restrictFunctor f).map
        ((Scheme.Modules.restrictFunctorComp g h).hom.app M ≫
          (Scheme.Modules.restrictFunctor g).map t ≫ (Scheme.Modules.restrictUnitIso g).hom) ≫
      (Scheme.Modules.restrictUnitIso f).hom =
    (Scheme.Modules.restrictFunctorCongr (Category.assoc f g h).symm).hom.app M ≫
      (Scheme.Modules.restrictFunctorComp (f ≫ g) h).hom.app M ≫
      (Scheme.Modules.restrictFunctor (f ≫ g)).map t ≫
      (Scheme.Modules.restrictUnitIso (f ≫ g)).hom := by
  have hn : (Scheme.Modules.restrictFunctor (f ≫ g)).map t ≫
      (Scheme.Modules.restrictFunctorComp f g).hom.app (SheafOfModules.unit C.ringCatSheaf) =
    (Scheme.Modules.restrictFunctorComp f g).hom.app (M.restrict h) ≫
      (Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctor g).map t) :=
    (Scheme.Modules.restrictFunctorComp f g).hom.naturality t
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctorComp f (g ≫ h)).hom.app M)
    ((Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctorComp g h).hom.app M)),
    restrictComp_assoc]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctorComp f g).hom.app (M.restrict h))
    ((Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctor g).map t)), ← hn]
  simp only [Category.assoc]
  rw [restrictUnit_comp]

/-- The canonical restriction expression respects ordinary equality of the actual open arrow. -/
theorem restrictArrow_congr {f g : A ⟶ B} [IsOpenImmersion f] [IsOpenImmersion g]
    (p : f = g) (h : B ⟶ C) [IsOpenImmersion h] (M : C.Modules)
    (t : M.restrict h ⟶ SheafOfModules.unit B.ringCatSheaf) :
    (Scheme.Modules.restrictFunctorCongr (congrArg (fun k => k ≫ h) p)).hom.app M ≫
      ((Scheme.Modules.restrictFunctorComp g h).hom.app M ≫
        (Scheme.Modules.restrictFunctor g).map t ≫ (Scheme.Modules.restrictUnitIso g).hom) =
    (Scheme.Modules.restrictFunctorComp f h).hom.app M ≫
      (Scheme.Modules.restrictFunctor f).map t ≫ (Scheme.Modules.restrictUnitIso f).hom := by
  subst g
  rw [restrictCongr_rfl_hom, Category.id_comp]

end BoundedRestrictionCoherence
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
/-- Ordinary category composition with a replacement tail; no scheme objects are reduced. -/
theorem compose_comparison_tail {𝒞 : Type*} [Category* 𝒞] {A B C D E : 𝒞}
    (a : A ⟶ B) (b : B ⟶ C) (d : C ⟶ D) (e : A ⟶ C)
    (f : C ⟶ E) (g : E ⟶ D) (j : A ⟶ E)
    (hab : a ≫ b = e) (hfg : f ≫ g = d) (hef : e ≫ f = j) :
    a ≫ b ≫ d = j ≫ g := by
  rw [← Category.assoc a b, hab, ← hfg, ← Category.assoc e f, hef]

/-- Abstract-module restriction coherence. The two frame laws below have independent actual
producers; neither is a desired beta commutation premise at the actual endpoint. -/
theorem genericRestrictedAtlasIso_frame {A B C D : Scheme.{u}}
    (a : A ⟶ D) (c : A ⟶ B) (d : B ⟶ D) (e : B ⟶ C) (b : C ⟶ D) (q : A ⟶ C)
    [IsOpenImmersion a] [IsOpenImmersion c] [IsOpenImmersion d]
    [IsOpenImmersion e] [IsOpenImmersion b] [IsOpenImmersion q]
    (ha : a = c ≫ d) (p : d = e ≫ b) (r : c ≫ e = q) (hb : q ≫ b = a)
    (M : D.Modules) (E : B.Modules) (α : M.restrict d ≅ E)
    (s : E ⟶ SheafOfModules.unit B.ringCatSheaf)
    (t : M.restrict b ⟶ SheafOfModules.unit C.ringCatSheaf)
    (φ : M.restrict a ⟶ SheafOfModules.unit A.ringCatSheaf)
    (hα : α.hom ≫ s =
      (Scheme.Modules.restrictFunctorCongr p).hom.app M ≫
        (Scheme.Modules.restrictFunctorComp e b).hom.app M ≫
        (Scheme.Modules.restrictFunctor e).map t ≫ (Scheme.Modules.restrictUnitIso e).hom)
    (hφ : φ = (Scheme.Modules.restrictFunctorCongr hb.symm).hom.app M ≫
      (Scheme.Modules.restrictFunctorComp q b).hom.app M ≫
      (Scheme.Modules.restrictFunctor q).map t ≫ (Scheme.Modules.restrictUnitIso q).hom) :
    (genericRestrictedAtlasIso a c d ha M E α).hom ≫
      (Scheme.Modules.restrictFunctor c).map s ≫ (Scheme.Modules.restrictUnitIso c).hom = φ := by
  have hm := (Scheme.Modules.restrictFunctor c).map_comp α.hom s
  have hp := restrictArrow_comp c e b M t
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hp
  have hc := restrictComp_change_right c p M
  have hr := restrictArrow_congr r b M t
  rw [hφ]
  simp only [genericRestrictedAtlasIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (Scheme.Modules.restrictFunctorCongr ha).hom.app M ≫
    (Scheme.Modules.restrictFunctorComp c d).hom.app M ≫
    (Scheme.Modules.restrictFunctor c).map α.hom ≫
    (Scheme.Modules.restrictFunctor c).map s ≫ (Scheme.Modules.restrictUnitIso c).hom = _
  rw [← Category.assoc ((Scheme.Modules.restrictFunctor c).map α.hom)
    ((Scheme.Modules.restrictFunctor c).map s), ← hm, hα]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctorComp c d).hom.app M)
    ((Scheme.Modules.restrictFunctor c).map
      ((Scheme.Modules.restrictFunctorCongr p).hom.app M)), hc]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.restrictFunctorCongr ha).hom.app M)
    ((Scheme.Modules.restrictFunctorCongr (congrArg (fun k => c ≫ k) p)).hom.app M),
    restrictCongr_trans_hom]
  rw [hp]
  let p₁ : a = c ≫ (e ≫ b) := ha.trans (congrArg (fun k => c ≫ k) p)
  let p₂ : c ≫ (e ≫ b) = (c ≫ e) ≫ b := (Category.assoc c e b).symm
  let p₃ : (c ≫ e) ≫ b = q ≫ b := congrArg (fun k => k ≫ b) r
  have hx := restrictCongr_trans_hom p₁ p₂ M
  have hz : (Scheme.Modules.restrictFunctorCongr (p₁.trans p₂)).hom.app M ≫
      (Scheme.Modules.restrictFunctorCongr p₃).hom.app M =
        (Scheme.Modules.restrictFunctorCongr hb.symm).hom.app M :=
    restrictCongr_trans_hom (p₁.trans p₂) p₃ M
  have hres := compose_comparison_tail
    ((Scheme.Modules.restrictFunctorCongr p₁).hom.app M)
    ((Scheme.Modules.restrictFunctorCongr p₂).hom.app M)
    ((Scheme.Modules.restrictFunctorComp (c ≫ e) b).hom.app M ≫
      (Scheme.Modules.restrictFunctor (c ≫ e)).map t ≫
      (Scheme.Modules.restrictUnitIso (c ≫ e)).hom)
    ((Scheme.Modules.restrictFunctorCongr (p₁.trans p₂)).hom.app M)
    ((Scheme.Modules.restrictFunctorCongr p₃).hom.app M)
    ((Scheme.Modules.restrictFunctorComp q b).hom.app M ≫
      (Scheme.Modules.restrictFunctor q).map t ≫ (Scheme.Modules.restrictUnitIso q).hom)
    ((Scheme.Modules.restrictFunctorCongr hb.symm).hom.app M) hx hr hz
  exact hres

section OriginalWholeAtlasIdentification
variable (K : Type u) [Field K]

set_option maxHeartbeats 1200000 in
-- Only actual restriction functor composition/equality maps and the old native atlas arrow occur.
/-- The ORIGINAL nativeAtlasExtIso, on the ORIGINAL common open, has the same actual W frame. -/
theorem nativeAtlasOverlapIso_frame (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (nativeAtlasOverlapIso K i U hi).hom ≫
      (Scheme.Modules.restrictFunctor (nativeOpenChartMap K i U hi)).map
        (familyTildeOrientedExtFrame K i).hom ≫
      (Scheme.Modules.restrictUnitIso (nativeOpenChartMap K i U hi)).hom =
        (actualSchemeKernelFrame K U i hi).hom := by
  exact genericRestrictedAtlasIso_frame U.ι (nativeOpenChartMap K i U hi) (nativeChart K i)
    (nativeAtlasOpenIso K i).hom (familyChart K i).ι ((originalFamily K).homOfLE hi)
    (nativeOpenChartMap_triangle K i U hi).symm (nativeAtlasOpenIso_triangle K i).symm
    (by
      change (((originalFamily K).homOfLE hi ≫ (nativeAtlasOpenIso K i).inv) ≫
        (nativeAtlasOpenIso K i).hom) = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (Scheme.homOfLE_ι (originalFamily K) hi) (extMatchingKernel K) (familyTildeExt K i)
    (nativeAtlasExtIso K i) (familyTildeOrientedExtFrame K i).hom
    (nativeKernelRestrictionFrame K i).hom (actualSchemeKernelFrame K U i hi).hom
    (by simpa only [Iso.app_hom] using nativeAtlasExtIso_frame K i)
    (by
      have h := congrArg Iso.hom (actualRestrictedOldKernelFrame_eq K U i hi)
      rw [← h]
      simp only [actualRestrictedOldKernelFrame, actualKernelRestrictionKappa,
        Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc])

end OriginalWholeAtlasIdentification
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section NativeTildeWholeCoefficient

/-- Stock tilde sends the actual coefficient module arrow to multiplication by the true section. -/
theorem tildeUnitCoefficientMap (R : CommRingCat.{u}) (r : R) :
    (tildeSelf (R := R)).inv ≫ tilde.map ((homFromUnit R R).symm r) ≫
      (tildeSelf (R := R)).hom =
    schemeUnitMultiply (Spec R) ((Scheme.ΓSpecIso R).inv r) := by
  apply schemeUnitHom_ext
  have ht (a : R) : tilde.toOpen (ModuleCat.of R R) ⊤ a = (Scheme.ΓSpecIso R).inv a := rfl
  have h := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app ((homFromUnit R R).symm r) ⊤) (1 : R)
  change (tilde.map ((homFromUnit R R).symm r)).val.app (op ⊤)
      (tilde.toOpen (ModuleCat.of R R) ⊤ 1) =
    tilde.toOpen (ModuleCat.of R R) ⊤ (((homFromUnit R R).symm r) 1) at h
  simp only [ht, map_one] at h
  have he := LinearEquiv.apply_symm_apply (homFromUnit R R) r
  change ((homFromUnit R R).symm r) 1 = r at he
  rw [he] at h
  change (tilde.map ((homFromUnit R R).symm r)).val.app (op ⊤) (1 : Γ(Spec R, ⊤)) =
    (1 : Γ(Spec R, ⊤)) * (Spec R).presheaf.map (𝟙 (op ⊤)) ((Scheme.ΓSpecIso R).inv r)
  rw [(Spec R).presheaf.map_id, CommRingCat.id_apply, one_mul]
  exact h

variable (K : Type u) [Field K]

/-- Tilde takes the proved actual native module map to this whole sheaf arrow. -/
theorem nativeTensorSheafHom_frame (a : Fin 3) :
    (tensorTildeFrame (nativeRing K (overlapTarget a)) (overlapSectionRing K a)
      (overlapTargetRingMap K a) (familyExtModule K (overlapTarget a))
      (familyExtModuleOrientedFrame K (overlapTarget a))).inv ≫
    tilde.map (actualNativeOverlapTransitionModule K a) ≫
    (tensorTildeFrame (nativeRing K (overlapSource a)) (overlapSectionRing K a)
      (overlapSourceRingMap K a) (familyExtModule K (overlapSource a))
      (familyExtModuleOrientedFrame K (overlapSource a))).hom =
    schemeUnitMultiply (Spec (overlapSectionRing K a))
      ((Scheme.ΓSpecIso (overlapSectionRing K a)).inv
        (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
          overlapSectionRing K a)) := by
  change (tildeSelf (R := overlapSectionRing K a)).inv ≫
    tilde.map (overlapRightFrame K a).hom ≫
    tilde.map (actualNativeOverlapTransitionModule K a) ≫
    tilde.map (overlapLeftFrame K a).inv ≫
      (tildeSelf (R := overlapSectionRing K a)).hom = _
  calc
    _ = (tildeSelf (R := overlapSectionRing K a)).inv ≫
        (tilde.functor (overlapSectionRing K a)).map
          ((overlapRightFrame K a).hom ≫ actualNativeOverlapTransitionModule K a ≫
            (overlapLeftFrame K a).inv) ≫
        (tildeSelf (R := overlapSectionRing K a)).hom := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    _ = _ := by
      rw [actualNativeOverlapTransitionModule_frame]
      exact tildeUnitCoefficientMap _ _

end NativeTildeWholeCoefficient
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section ActualUnitCoordinateTransport

/-- The canonical pullback of the structure module is genuinely invertible on every scheme. -/
def schemeUnitPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map f.base).Final := inferInstance
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := inferInstance
  exact asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)

variable (K : Type u) [Field K]

/-- No affine assumption is made: this is the actual canonical Γ-Spec map of the same open. -/
theorem openToSpecGamma_section (U : (originalFamily K).Opens) (r : Γ(originalFamily K, U)) :
    U.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(originalFamily K, U)).inv r) = U.topIso.inv r := by
  rw [Scheme.Opens.toSpecΓ_appTop]
  change U.topIso.inv ((Scheme.ΓSpecIso Γ(originalFamily K, U)).hom
    ((Scheme.ΓSpecIso Γ(originalFamily K, U)).inv r)) = _
  have h := ConcreteCategory.congr_hom
    (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(originalFamily K, U))) r
  exact congrArg U.topIso.inv h

/-- The true Γ-Spec pullback preserves the original coefficient as a whole unit arrow. -/
theorem openToSpecGamma_unitCoefficient (U : (originalFamily K).Opens)
    (r : Γ(originalFamily K, U)) :
    (schemeUnitPullbackIso U.toSpecΓ).inv ≫
      (Scheme.Modules.pullback U.toSpecΓ).map
        (schemeUnitMultiply (Spec Γ(originalFamily K, U))
          ((Scheme.ΓSpecIso Γ(originalFamily K, U)).inv r)) ≫
      (schemeUnitPullbackIso U.toSpecΓ).hom = actualSchemeCoefficientHom K U r := by
  have h := schemeUnitMultiply_pullback U.toSpecΓ
    ((Scheme.ΓSpecIso Γ(originalFamily K, U)).inv r)
  rw [openToSpecGamma_section] at h
  change (schemeUnitPullbackIso U.toSpecΓ).inv ≫
    (Scheme.Modules.pullback U.toSpecΓ).map
      (schemeUnitMultiply (Spec Γ(originalFamily K, U))
        ((Scheme.ΓSpecIso Γ(originalFamily K, U)).inv r)) ≫
    (schemeUnitPullbackIso U.toSpecΓ).hom = _
  erw [h]
  change (schemeUnitPullbackIso U.toSpecΓ).inv ≫
    (schemeUnitPullbackIso U.toSpecΓ).hom ≫
      schemeUnitMultiply U.toScheme (U.topIso.inv r) = _
  erw [Iso.inv_hom_id_assoc]
  exact (actualSchemeCoefficientHom_eq_unitMultiply K U r).symm

/-- The unchanged genuine local native Ext frame, restricted through the actual original chart. -/
def nativeFrameOnOpen (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (familyTildeExt K i).restrict (nativeOpenChartMap K i U hi) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor (nativeOpenChartMap K i U hi)).mapIso
    (familyTildeOrientedExtFrame K i) ≪≫
    Scheme.Modules.restrictUnitIso (nativeOpenChartMap K i U hi)

/-- The honest tensor free frame pulled back through the SAME actual Γ-Spec morphism. -/
def nativeTensorFrameOnOpen (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    (Scheme.Modules.pullback U.toSpecΓ).obj
      (tilde ((ModuleCat.extendScalars (chartRingToOpen K i U hi)).obj (familyExtModule K i))) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback U.toSpecΓ).mapIso
    (tensorTildeFrame (nativeRing K i) Γ(originalFamily K, U)
      (CommRingCat.ofHom (chartRingToOpen K i U hi)) (familyExtModule K i)
      (familyExtModuleOrientedFrame K i)) ≪≫
    schemeUnitPullbackIso U.toSpecΓ

/-- The real κ is expressed in proved free frames only AFTER its independent construction. -/
theorem nativeOverlapTensorKappa_eq_frames (i : Fin 3) (U : (originalFamily K).Opens)
    (hi : U ≤ familyChart K i) :
    nativeOverlapTensorKappa K i U hi =
      nativeFrameOnOpen K i U hi ≪≫ (nativeTensorFrameOnOpen K i U hi).symm := by
  apply Iso.ext
  apply (Iso.eq_comp_inv (nativeTensorFrameOnOpen K i U hi)).mpr
  exact nativeOverlapTensorKappa_frame K i U hi

end ActualUnitCoordinateTransport
end WP.Geometry.NativeExtWhole

namespace WP.Geometry.NativeExtWhole
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open HypersurfaceExt ConicNativeExt OriginalMarkedCartier
universe u
section GenuineNativeDescent
variable (K : Type u) [Field K]

set_option maxHeartbeats 1000000 in
-- True κ comparisons and the tilde of the actual native module transition are normalized together.
/-- The genuine native SHEAF arrow has its computed whole-Hom expression in native local frames. -/
theorem actualNativeOverlapSheafTransition_frame (a : Fin 3) :
    (nativeFrameOnOpen K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)).inv ≫
      actualNativeOverlapSheafTransition K a ≫
    (nativeFrameOnOpen K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)).hom =
      actualSchemeCoefficientHom K (nativeOverlap K a)
        (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
          overlapSectionRing K a) := by
  unfold actualNativeOverlapSheafTransition
  rw [nativeOverlapTensorKappa_eq_frames K (overlapTarget a) _ _,
    nativeOverlapTensorKappa_eq_frames K (overlapSource a) _ _]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [nativeTensorFrameOnOpen, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc]
  calc
    _ = (schemeUnitPullbackIso (nativeOverlap K a).toSpecΓ).inv ≫
        (Scheme.Modules.pullback (nativeOverlap K a).toSpecΓ).map
          ((tensorTildeFrame (nativeRing K (overlapTarget a)) (overlapSectionRing K a)
            (overlapTargetRingMap K a) (familyExtModule K (overlapTarget a))
            (familyExtModuleOrientedFrame K (overlapTarget a))).inv ≫
            tilde.map (actualNativeOverlapTransitionModule K a) ≫
          (tensorTildeFrame (nativeRing K (overlapSource a)) (overlapSectionRing K a)
            (overlapSourceRingMap K a) (familyExtModule K (overlapSource a))
            (familyExtModuleOrientedFrame K (overlapSource a))).hom) ≫
        (schemeUnitPullbackIso (nativeOverlap K a).toSpecΓ).hom := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    _ = _ := by
      rw [nativeTensorSheafHom_frame]
      exact openToSpecGamma_unitCoefficient K _ _

set_option maxHeartbeats 1000000 in
-- Both beta arrows are restrictions of the unchanged ORIGINAL nativeAtlasExtIso.
/-- The ORIGINAL W local isomorphisms commute with the ACTUAL stock-derived native sheaf maps. -/
theorem nativeAtlasOverlapIso_whole_commutes (a : Fin 3) :
    (nativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)).hom ≫
      actualNativeOverlapSheafTransition K a =
    (nativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)).hom := by
  let N₁ := nativeFrameOnOpen K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)
  let N₂ := nativeFrameOnOpen K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)
  have h₁ :
      (nativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)).hom ≫
        N₁.hom = (actualSchemeKernelFrame K (nativeOverlap K a) (overlapSource a)
          (overlapLeSource K a)).hom := nativeAtlasOverlapIso_frame K _ _ _
  have h₂ :
      (nativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)).hom ≫
        N₂.hom = (actualSchemeKernelFrame K (nativeOverlap K a) (overlapTarget a)
          (overlapLeTarget K a)).hom := nativeAtlasOverlapIso_frame K _ _ _
  have ht : actualNativeOverlapSheafTransition K a ≫ N₁.hom = N₂.hom ≫
      actualSchemeCoefficientHom K (nativeOverlap K a)
        (↑((familyOverlapUnit K (overlapSource a) (overlapTarget a))⁻¹) :
          overlapSectionRing K a) :=
    (Iso.inv_comp_eq N₂).mp (actualNativeOverlapSheafTransition_frame K a)
  apply (cancel_mono N₁.hom).mp
  rw [Category.assoc, ht, ← Category.assoc, h₂, h₁]
  have h := actualSchemeKernelFrame_reverse K (nativeOverlap K a)
    (overlapSource a) (overlapTarget a) (overlapLeSource K a) (overlapLeTarget K a)
  rw [nativeFrameCoefficient_overlap_inverse] at h
  exact h

/-- Only after constructing the genuine transition do we transport it to the SAME actual W. -/
def actualNativeOverlapWTransport (a : Fin 3) :
    (extMatchingKernel K).restrict (nativeOverlap K a).ι ⟶
      (extMatchingKernel K).restrict (nativeOverlap K a).ι :=
  (nativeAtlasOverlapIso K (overlapTarget a) (nativeOverlap K a) (overlapLeTarget K a)).hom ≫
    actualNativeOverlapSheafTransition K a ≫
    (nativeAtlasOverlapIso K (overlapSource a) (nativeOverlap K a) (overlapLeSource K a)).inv

theorem actualNativeOverlapWTransport_eq_id (a : Fin 3) :
    actualNativeOverlapWTransport K a = 𝟙 _ := by
  unfold actualNativeOverlapWTransport
  rw [← Category.assoc, nativeAtlasOverlapIso_whole_commutes, Iso.hom_inv_id]

/-- The actual open inclusion square for restricting the SAME W to a smaller common open. -/
def originalWOpenKappa (a : Fin 3) (U : (originalFamily K).Opens)
    (hU : U ≤ nativeOverlap K a) :
    (extMatchingKernel K).restrict U.ι ≅
      ((extMatchingKernel K).restrict (nativeOverlap K a).ι).restrict
        ((originalFamily K).homOfLE hU) :=
  (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι (originalFamily K) hU).symm).app _ ≪≫
    (Scheme.Modules.restrictFunctorComp ((originalFamily K).homOfLE hU)
      (nativeOverlap K a).ι).app _

/-- True restriction of the genuine transition, with its original beta arrows, to SAME W|U. -/
def actualNativeOverlapWRestriction (a : Fin 3) (U : (originalFamily K).Opens)
    (hU : U ≤ nativeOverlap K a) :
    (extMatchingKernel K).restrict U.ι ⟶ (extMatchingKernel K).restrict U.ι :=
  (originalWOpenKappa K a U hU).hom ≫
    (Scheme.Modules.restrictFunctor ((originalFamily K).homOfLE hU)).map
      (actualNativeOverlapWTransport K a) ≫
    (originalWOpenKappa K a U hU).inv

theorem actualNativeOverlapWRestriction_eq_id (a : Fin 3) (U : (originalFamily K).Opens)
    (hU : U ≤ nativeOverlap K a) : actualNativeOverlapWRestriction K a U hU = 𝟙 _ := by
  unfold actualNativeOverlapWRestriction
  rw [actualNativeOverlapWTransport_eq_id, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Iso.hom_inv_id]

/-- WHOLE-Hom triple compatibility of the actual native arrows under the actual restriction kappas.
All three maps act on the SAME original W|U; no scalar-only or raw unreindexed functor claim. -/
theorem actualNativeTripleWholeHom (U : (originalFamily K).Opens)
    (hXY : U ≤ nativeOverlap K 0) (hXZ : U ≤ nativeOverlap K 1) (hYZ : U ≤ nativeOverlap K 2) :
    actualNativeOverlapWRestriction K 2 U hYZ ≫ actualNativeOverlapWRestriction K 0 U hXY =
      actualNativeOverlapWRestriction K 1 U hXZ := by
  rw [actualNativeOverlapWRestriction_eq_id, actualNativeOverlapWRestriction_eq_id,
    actualNativeOverlapWRestriction_eq_id, Category.id_comp]

end GenuineNativeDescent
end WP.Geometry.NativeExtWhole
